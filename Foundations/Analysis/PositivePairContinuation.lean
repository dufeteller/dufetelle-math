/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PointwiseUnitSeries
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! Continuation of the positive quotient and square root about a reference triple. -/

open Filter
open scoped Ring Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {Y Ω : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : PointwiseBanachAlgebraData Y Ω) [CompleteSpace Y]

local notation "A" => PointwiseBanachAlgebra D
local notation "V" => (A × A × A)
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)

private theorem half_mem_unit {B : Type*} [NormedAddCommGroup B] {b : B}
    (hb : ‖b‖ ≤ 1/2) : b ∈ Metric.eball (0 : B) 1 := by
  rw [← ENNReal.ofReal_one,Metric.eball_ofReal]
  exact mem_ball_zero_iff.mpr (hb.trans_lt (by norm_num))

/-- The two physical increments extend analytically from every reference triple
in the half-ball with the prescribed quotient and positive square root. -/
theorem exists_positivePairContinuation (h₀ p₀ k₀ z₀ w₀ : A)
    (hh : ‖h₀‖ ≤ 1/2) (hp : ‖p₀‖ ≤ 1/2) (hk : ‖k₀‖ ≤ 1/2)
    (hz : ‖z₀‖ ≤ 1/2) (hw : ‖w₀‖ ≤ 1/2)
    (he : (1+z₀)*(1+k₀) = (1+h₀)*(1+p₀)) (hs : (1+w₀)^2 = 1+z₀) :
    ∃ f : V → A × A, AnalyticAt ℝ f (h₀,p₀,k₀) ∧ f (h₀,p₀,k₀) = (z₀,w₀) ∧
      ∀ᶠ t in 𝓝 (h₀,p₀,k₀), ∀ i,
        let q := (1+ev i t.1)*(1+ev i t.2.1)/(1+ev i t.2.2)
        0 < q ∧ ev i (1+(f t).1) = q ∧ ev i (1+(f t).2) = Real.sqrt q := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨fun _ => (z₀,w₀),analyticAt_const,rfl,Eventually.of_forall fun _ i => isEmptyElim i⟩
  let t₀ := (h₀,p₀,k₀)
  let Z (t : V) := (1+t.1)*(1+t.2.1)*(1+t.2.2)⁻¹ʳ - 1
  let R := (banachBinomialSeries ℝ A ((1 : ℝ)/2)).sum
  have H := hasPointwiseUnitSeries D
  have hZ : AnalyticAt ℝ Z t₀ := by
    have h₁ : AnalyticAt ℝ (fun t : V => 1+t.1) t₀ := analyticAt_const.add analyticAt_fst
    have h₂ : AnalyticAt ℝ (fun t : V => 1+t.2.1) t₀ :=
      analyticAt_const.add (analyticAt_fst.comp analyticAt_snd)
    have h₃ : AnalyticAt ℝ (fun t : V => t.2.2) t₀ := analyticAt_snd.comp analyticAt_snd
    have hI₀ : AnalyticAt ℝ (fun x : A => (1+x)⁻¹ʳ) k₀ :=
      H.1.analyticAt_of_mem (half_mem_unit hk)
    have hI := hI₀.comp_of_eq h₃ rfl
    exact ((h₁.mul h₂).mul hI).sub analyticAt_const
  have hz₀ : Z t₀ = z₀ := by
    change (1+h₀)*(1+p₀)*(1+k₀)⁻¹ʳ - 1 = z₀
    rw [← he,mul_assoc,Ring.mul_inverse_cancel _ (isUnit_one_add_and_norm_inverse_le_of_half k₀ hk).1,
      mul_one,add_sub_cancel_left]
  have hR : AnalyticAt ℝ R (Z t₀) := by
    rw [hz₀]
    exact H.2.1.analyticAt_of_mem (half_mem_unit hz)
  have hw₀ : R z₀ = 1+w₀ := by
    apply PointwiseBanachAlgebra.ext_eval
    intro i
    have hpos := (H.2.2 w₀ (hw.trans_lt (by norm_num)) i).1
    have hsq := congrArg (ev i) hs
    rw [map_pow,map_add,map_add,map_one] at hsq
    refine (H.2.2 z₀ (hz.trans_lt (by norm_num)) i).2.2.trans ?_
    rw [← hsq,Real.sqrt_sq hpos.le,map_add,map_one]
  refine ⟨fun t => (Z t,R (Z t)-1),hZ.prod ((hR.comp hZ).sub analyticAt_const),?_,?_⟩
  · exact Prod.ext hz₀ ((congrArg (fun z => R z - 1) hz₀).trans (by rw [hw₀,add_sub_cancel_left]))
  have ht₀ : ‖t₀‖ < 1 := (max_le hh (max_le hp hk)).trans_lt (by norm_num)
  have hsmall : ∀ᶠ t in 𝓝 t₀, ‖t‖ < 1 :=
    (continuousAt_id (x := t₀)).norm.eventually (gt_mem_nhds ht₀)
  have hsmallZ : ∀ᶠ t in 𝓝 t₀, ‖Z t‖ < 1 :=
    hZ.continuousAt.norm.eventually (gt_mem_nhds (show ‖Z t₀‖ < 1 by
      rw [hz₀]
      exact hz.trans_lt (by norm_num)))
  filter_upwards [hsmall,hsmallZ] with t ht htZ i
  have h₁ := H.2.2 _ ((norm_fst_le t).trans_lt ht) i
  have h₂ := (norm_snd_le t).trans_lt ht
  have h₃ := H.2.2 _ ((norm_fst_le t.2).trans_lt h₂) i
  have h₄ := H.2.2 _ ((norm_snd_le t.2).trans_lt h₂) i
  let q := (1+ev i t.1)*(1+ev i t.2.1)/(1+ev i t.2.2)
  have hQ : ev i (1+Z t) = q := by
    unfold Z q
    rw [add_sub_cancel,map_mul,map_mul,h₄.2.1,map_add,map_add,map_one,div_eq_mul_inv]
  refine ⟨div_pos (mul_pos h₁.1 h₃.1) h₄.1,hQ,?_⟩
  change ev i (1+(R (Z t)-1)) = Real.sqrt q
  rw [add_sub_cancel,← hQ,map_add,map_one]
  exact (H.2.2 _ htZ i).2.2

end DufetelleMath.Analysis
