/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRelativeFluxProfiles
import Foundations.Analysis.PointwiseUnitSeries
import Foundations.Analysis.LocalQuadraticDifference

/-! The relative price coefficient and its square root as functions of three scalar jets. -/

open Metric
open scoped Ring

set_option autoImplicit false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : PointwiseBanachAlgebraData X Ω)

local notation "A" => PointwiseBanachAlgebra D
local notation "E" => (A × A × A)
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)
local notation "H" => ContinuousLinearMap.fst ℝ A (A × A)
local notation "P" => (ContinuousLinearMap.fst ℝ A A).comp (ContinuousLinearMap.snd ℝ A (A × A))
local notation "K" => (ContinuousLinearMap.snd ℝ A A).comp (ContinuousLinearMap.snd ℝ A (A × A))

/-- The market increment and the two scalar moments are independent arguments.
The linear terms are the full and half differences of the three increments. -/
def HasCIRRelativePriceExpansion [CompleteSpace X] : Prop :=
  let f := cirRelativeFluxProfiles 0 H P K
  let L := H + P - K
  let d := L.prod ((1/2 : ℝ) • L)
  let R (x : E) := f x - (1,1) - d x
  AnalyticAt ℝ f 0 ∧ HasFDerivAt f d 0 ∧
  (∀ x : E, ‖x‖ < 1 → ∀ t : Ω,
    let q := (1 + ev t x.1) * (1 + ev t x.2.1) / (1 + ev t x.2.2)
    0 < q ∧ ev t (f x).1 = q ∧ ev t (f x).2 = Real.sqrt q) ∧
  ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    (∀ x ∈ ball (0 : E) r, ‖R x‖ ≤ C*‖x‖^2) ∧
    ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r,
      ‖R x - R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖

/-- Faithful scalar evaluation identifies the two physical branches. Analyticity gives
a two-point remainder bound in the full algebra norm, including the weak derivatives. -/
theorem hasCIRRelativePriceExpansion [CompleteSpace X] [Nonempty Ω] :
    HasCIRRelativePriceExpansion D := by
  unfold HasCIRRelativePriceExpansion
  intro f L d R
  have ha := cirRelativeFluxProfiles_analytic_and_deriv (0 : E →L[ℝ] A) H P K
  have hd : HasFDerivAt f d 0 := by
    simpa only [zero_add] using ha.2
  have hp (x : E) (hx : ‖x‖ < 1) (t : Ω) :
      let q := (1 + ev t x.1) * (1 + ev t x.2.1) / (1 + ev t x.2.2)
      0 < q ∧ ev t (f x).1 = q ∧ ev t (f x).2 = Real.sqrt q := by
    have h₁ := (norm_fst_le x).trans_lt hx
    have h₂ := (norm_snd_le x).trans_lt hx
    have h₃ := (norm_fst_le x.2).trans_lt h₂
    have h₄ := (norm_snd_le x.2).trans_lt h₂
    have h := realAlgHom_cirRelativeFluxProfiles (ev t) 0 H P K x h₁ h₃ h₄
    have pos := (hasPointwiseUnitSeries D).2.2
    refine ⟨div_pos (mul_pos (pos _ h₁ t).1 (pos _ h₃ t).1) (pos _ h₄ t).1,?_⟩
    simp only [zero_apply,map_zero,add_zero,one_mul] at h
    exact h
  have hzero : f 0 = (1,1) := by
    have h := hp 0 (by simp)
    apply Prod.ext
    · apply PointwiseBanachAlgebra.ext_eval
      intro t
      simpa using (h t).2.1
    · apply PointwiseBanachAlgebra.ext_eval
      intro t
      simpa using (h t).2.2
  refine ⟨ha.1,hd,hp,?_⟩
  obtain ⟨r,C,hr,hC,h⟩ := exists_analytic_taylorRemainder_difference_le f 0 ha.1
  have hR : ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r,
      ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖ := by
    simpa only [R, hzero, hd.fderiv, sub_zero] using h
  have hz : R 0 = 0 := by simp [R,hzero]
  refine ⟨r,C,hr,hC,?_,hR⟩
  intro x hx
  have Hx := hR x hx 0 (mem_ball_self hr)
  rw [hz,sub_zero,norm_zero,max_eq_left (norm_nonneg x),sub_zero] at Hx
  simpa only [mul_assoc,← pow_two] using Hx

end DufetelleMath.MathematicalFinance.BanachLSV
