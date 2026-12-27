/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# From dyadic score estimates to a summable source

Here f(t) is the order-j moment of the score against the scalar marginal.
No pointwise-in-time majorant is used to pass from (15) to (26).
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Calibration.V5
noncomputable section

variable {T j C : ℝ} {f : ℝ → ℝ}

/-- The time estimate (15), with genuine integrability on each band. -/
def ScoreBands (T j C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → 2*τ ≤ T → IntegrableOn f (Ioc τ (2*τ)) ∧
    (∫ t in Ioc τ (2*τ), ‖f t‖) ≤ C * τ^(1-j/2)

/-- A sufficient criterion for (15) satisfied by the earlier smooth targets. -/
theorem score_bands_of_pointwise (hj : 0 ≤ j) (hC : 0 ≤ C) (hm : Measurable f)
    (hf : ∀ t ∈ Ioc 0 T, ‖f t‖ ≤ C / t^(j/2)) : ScoreBands T j C f := by
  intro τ hτ ht
  have hh : ∀ᵐ t ∂volume.restrict (Ioc τ (2*τ)), ‖f t‖ ≤ C / τ^(j/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact (hf t ⟨hτ.trans h.1,h.2.trans ht⟩).trans
      (div_le_div_of_nonneg_left hC (rpow_pos_of_pos hτ _)
        (rpow_le_rpow hτ.le h.1.le (by positivity)))
  have hi : IntegrableOn f (Ioc τ (2*τ)) :=
    (integrable_const _).mono' hm.aestronglyMeasurable hh
  refine ⟨hi,(integral_mono_ae hi.norm (integrable_const _) hh).trans_eq ?_⟩
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    show 2*τ-τ=τ by ring, ENNReal.toReal_ofReal hτ.le,smul_eq_mul,
    Real.rpow_sub hτ, Real.rpow_one]
  ring

private theorem score_slab (hj : 0 ≤ j) (hC : 0 ≤ C) (h : ScoreBands T j C f)
    {τ : ℝ} (hτ : 0 < τ) (ht : 2*τ ≤ T) :
    let F := fun t => t^j * f t
    IntegrableOn F (Ioc τ (2*τ)) ∧
      (∫ t in Ioc τ (2*τ), ‖F t‖) ≤ (2^j * C * T^(j/2)) * τ := by
  intro F
  obtain ⟨hi,hb⟩ := h τ hτ ht
  have he : ∀ᵐ t ∂volume.restrict (Ioc τ (2*τ)), ‖F t‖ ≤ (2*τ)^j * ‖f t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h'
    have hp := hτ.trans h'.1
    unfold F
    rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le j)]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow hp.le h'.2 hj) (norm_nonneg _)
  have hc := hi.norm.const_mul ((2*τ)^j)
  have hF := hc.mono' ((measurable_id.pow_const j).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) he
  refine ⟨hF,(integral_mono_ae hF.norm hc he).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  have hpow : τ^j * τ^(1-j/2) = τ^(j/2) * τ := by
    rw [← rpow_add hτ,show j+(1-j/2) = j/2+1 by ring,rpow_add_one hτ.ne']
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hτ.le,
    show 2^j*τ^j*(C*τ^(1-j/2)) = 2^j*C*(τ^j*τ^(1-j/2)) by ring,hpow,← mul_assoc]
  have hτ' : τ ≤ T := by linarith
  gcongr

/-- Both time integrals in (26), including the singular initial end. -/
theorem ScoreBands.summation (h : ScoreBands T j C f)
    (hT : 0 < T) (hj : 0 ≤ j) (hC : 0 ≤ C) :
    IntegrableOn (fun t => t^j * f t) (Ioc 0 T) ∧
    ∀ δ > 0, IntegrableOn f (Ioc δ T) := by
  let τ (n : ℕ) := T/2 * (1/2:ℝ)^n
  let S (n : ℕ) := Ioc (τ n) (2*τ n)
  have hτ (n : ℕ) : 0 < τ n := by unfold τ; positivity
  have hτ' (n : ℕ) : 2*τ n ≤ T := by
    unfold τ
    rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_of_le_one_right hT.le (pow_le_one₀ (by norm_num) (by norm_num))
  have cover : Ioc 0 T ⊆ ⋃ n, S n := by
    intro t ht
    have tend : Tendsto τ atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num : (1:ℝ)/2 < 1)).const_mul (T/2)
    obtain ⟨n,hn⟩ := (tend.eventually (gt_mem_nhds ht.1)).exists
    induction n with
    | zero => exact mem_iUnion.mpr ⟨0,hn,ht.2.trans_eq (by simp [τ]; ring)⟩
    | succ n ih =>
      rcases lt_or_ge (τ n) t with hh|hh
      · exact ih hh
      exact mem_iUnion.mpr ⟨n+1,hn,hh.trans_eq (by unfold τ; rw [pow_succ]; ring)⟩
  have hh (n : ℕ) := score_slab hj hC h (hτ n) (hτ' n)
  have hs : Summable τ := summable_geometric_two.mul_left (T/2)
  have hr : IntegrableOn (fun t => t^j * f t) (Ioc 0 T) :=
    (integrableOn_iUnion_of_summable_integral_norm (s := S) (fun n => (hh n).1)
      (.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
        (fun n => (hh n).2) (hs.mul_left (2^j * C * T^(j/2))))).mono_set cover
  refine ⟨hr,fun δ hδ => ?_⟩
  have hi := hr.mono_set (Ioc_subset_Ioc_left (b := T) hδ.le)
  have hm := (measurable_id.pow_const j).aestronglyMeasurable
    (μ := volume.restrict (Ioc δ T))
  have hme : AEStronglyMeasurable f (volume.restrict (Ioc δ T)) := by
    refine ((hi.aestronglyMeasurable.aemeasurable.div hm.aemeasurable).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_div_cancel_left₀ _ (rpow_pos_of_pos (hδ.trans ht.1) j).ne'
  refine (hi.norm.div_const (δ^j)).mono' hme ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul,Real.norm_of_nonneg (rpow_nonneg (hδ.trans ht.1).le _)]
  exact (le_div_iff₀' (rpow_pos_of_pos hδ _)).mpr
    (mul_le_mul_of_nonneg_right (rpow_le_rpow hδ.le ht.1.le hj) (norm_nonneg _))

end
end LSV.Calibration.V5
