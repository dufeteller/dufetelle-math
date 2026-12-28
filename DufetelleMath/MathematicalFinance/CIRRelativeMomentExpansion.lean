/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRelativePriceExpansion

/-! Composition of the normalized price profiles with the two physical moments. -/

open Metric

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.Analysis.PointwiseBanachAlgebra

variable {Y Ω : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : PointwiseBanachAlgebraData Y Ω)

/-- Regard a scalar field as an element of the algebra with the rescaled norm. -/
noncomputable def ofBaseCLM : Y →L[ℝ] PointwiseBanachAlgebra D :=
  LinearMap.mkContinuous
    ({ toFun := fun y => ⟨y⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Y →ₗ[ℝ] PointwiseBanachAlgebra D)
    (D.bound : ℝ) (fun _ => le_rfl)

@[simp] theorem evalAlgHom_ofBaseCLM (t : Ω) (y : Y) :
    evalAlgHom t (ofBaseCLM D y) = D.eval y t := rfl

end DufetelleMath.Analysis.PointwiseBanachAlgebra

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

private theorem pullback_relative_bounds {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] (J : E →L[ℝ] F) {R : F → G} {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hQ : ∀ x ∈ ball (0 : F) r, ‖R x‖ ≤ C*‖x‖^2)
    (hD : ∀ x ∈ ball (0 : F) r, ∀ y ∈ ball (0 : F) r,
      ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖) :
    ∃ s M : ℝ, 0 < s ∧ 0 ≤ M ∧ (∀ x ∈ ball (0 : E) s, ‖J x‖ < 1) ∧
      (∀ x ∈ ball (0 : E) s, ‖R (J x)‖ ≤ M*‖x‖^2) ∧
      ∀ x ∈ ball (0 : E) s, ∀ y ∈ ball (0 : E) s,
        ‖R (J x)-R (J y)‖ ≤ M*max ‖x‖ ‖y‖*‖x-y‖ := by
  obtain ⟨s,hs,h⟩ := Metric.continuousAt_iff.mp (J.continuous.continuousAt (x := 0))
    (min 1 r) (lt_min zero_lt_one hr)
  have he (x : E) (hx : x ∈ ball (0 : E) s) : ‖J x‖ < min 1 r := by
    simpa only [map_zero,dist_zero_right] using h (mem_ball.mp hx)
  have hb (x : E) (hx : x ∈ ball (0 : E) s) : J x ∈ ball (0 : F) r := by
    rw [mem_ball,dist_zero_right]
    exact (lt_min_iff.mp (he x hx)).2
  refine ⟨s,C*‖J‖^2,hs,by positivity,fun x hx => (lt_min_iff.mp (he x hx)).1,?_,?_⟩
  · intro x hx
    refine (hQ _ (hb x hx)).trans ?_
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm x) 2) hC
  · intro x hx y hy
    refine (hD _ (hb x hx) _ (hb y hy)).trans ?_
    have hmax : max ‖J x‖ ‖J y‖ ≤ ‖J‖*max ‖x‖ ‖y‖ :=
      max_le ((J.le_opNorm x).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)))
        ((J.le_opNorm y).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))
    rw [← map_sub]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hmax hC) (J.le_opNorm (x-y))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

variable {X Y Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : PointwiseBanachAlgebraData Y Ω) (p k : X →L[ℝ] Y) [CompleteSpace Y]

local notation "A" => PointwiseBanachAlgebra D
local notation "E" => (A × X)
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)
local notation "H" => ContinuousLinearMap.fst ℝ A X
local notation "P" => (PointwiseBanachAlgebra.ofBaseCLM D).comp (p.comp (ContinuousLinearMap.snd ℝ A X))
local notation "K" => (PointwiseBanachAlgebra.ofBaseCLM D).comp (k.comp (ContinuousLinearMap.snd ℝ A X))

/-- The state enters through its two scalar moments. A single neighborhood controls
positivity, the quadratic remainder, and its two-point Lipschitz bound. -/
def HasCIRRelativeMomentExpansion : Prop :=
  let f := cirRelativeFluxProfiles 0 H P K
  let L := H + P - K
  let d := L.prod ((1/2 : ℝ) • L)
  let R (x : E) := f x - (1,1) - d x
  AnalyticAt ℝ f 0 ∧ HasFDerivAt f d 0 ∧
  ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    (∀ x ∈ ball (0 : E) r, ∀ t : Ω,
      let q := (1 + ev t x.1) * (1 + D.eval (p x.2) t) / (1 + D.eval (k x.2) t)
      0 < q ∧ ev t (f x).1 = q ∧ ev t (f x).2 = Real.sqrt q) ∧
    (∀ x ∈ ball (0 : E) r, ‖R x‖ ≤ C*‖x‖^2) ∧
    ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r,
      ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖

/-- Compose the three scalar arguments with the market projection and the two
bounded moment maps. The linear part is the market plus the first moment minus
the second moment, and half this value in the covariance channel. -/
theorem hasCIRRelativeMomentExpansion [Nonempty Ω] :
    HasCIRRelativeMomentExpansion D p k := by
  let J : E →L[ℝ] (A × A × A) := ContinuousLinearMap.prod H (ContinuousLinearMap.prod P K)
  have h := hasCIRRelativePriceExpansion D
  have ha := h.1
  have hd := h.2.1
  rw [← map_zero J] at ha hd
  obtain ⟨_,_,hr,hC,hQ,hD⟩ := h.2.2.2
  obtain ⟨r,C,hr',hC',hJ,hQ',hD'⟩ := pullback_relative_bounds J hr hC hQ hD
  exact ⟨ha.comp (J.analyticAt 0),hd.comp 0 J.hasFDerivAt,r,C,hr',hC',
    fun x hx t => h.2.2.1 (J x) (hJ x hx) t,hQ',hD'⟩

end DufetelleMath.MathematicalFinance.BanachLSV
