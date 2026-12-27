/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Mellin

/-!
# Exact threshold for the CIR inverse moments, including the critical index
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation
namespace Transition
variable {ν c d : ℝ} {μ η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  (H : Transition ν c d μ η)

include H

omit [IsProbabilityMeasure η] in
theorem upper_tail {s : ℝ} (hs : 0 < s) : laplace η s ≤ c^(-ν)*s^(-ν) := by
  rw [← mul_rpow H.scale.le hs.le]
  exact (H.bounds hs).2.trans (rpow_le_rpow_of_nonpos (mul_pos H.scale hs)
    (le_add_of_nonneg_left one_pos.le) (neg_nonpos.mpr H.shape.le))

omit [IsProbabilityMeasure η] in
/-- A positive constant is retained after averaging over the initial
factor. In particular there is no restriction on its mass at zero. -/
theorem lower_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ s ≥ 1, B*s^(-ν) ≤ laplace η s := by
  have hc := H.scale
  refine ⟨laplace μ (d/c) * (1+c)^(-ν),mul_pos H.lower_constant (by positivity),fun s hs => ?_⟩
  have hp := one_pos.trans_le hs
  rw [mul_assoc,← mul_rpow (by positivity) hp.le,mul_comm]
  apply le_trans _ (H.bounds hp).1
  apply mul_le_mul_of_nonneg_right _ H.lower_constant.le
  exact rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (neg_nonpos.mpr H.shape.le)

theorem inverse_moment {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun y => y^(-p)) η ↔ p < ν := by
  rcases hp.eq_or_lt with he|hp'
  · subst p
    simp [H.shape]
  rw [mellin_iff hp' H.positive]
  have hm : Measurable (fun s => s^(p-1)*laplace η s) :=
    (measurable_id.pow_const _).mul (laplace_measurable η)
  constructor
  · intro hi
    obtain ⟨B,hB,h⟩ := H.lower_tail
    have hh : IntegrableOn (fun s : ℝ => s^(p-ν-1)) (Ioi 1) := by
      refine ((IntegrableOn.mono_set hi (Ioi_subset_Ioi zero_le_one)).div_const B).mono'
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' : 1 < s := hs
      have hs₀ := zero_lt_one.trans hs'
      rw [Real.norm_of_nonneg (by positivity),le_div_iff₀ hB,
        show p-ν-1 = p-1 + -ν by ring,rpow_add hs₀,mul_assoc,mul_comm _ B]
      exact mul_le_mul_of_nonneg_left (h s hs'.le) (by positivity)
    linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp hh]
  intro h
  have hn (s : ℝ) : 0 ≤ laplace η s := integral_nonneg (fun _ => (exp_pos _).le)
  have hl : IntegrableOn (fun s => s^(p-1)*laplace η s) (Ioc 0 1) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := p-1) one_pos).mpr
      (by linarith)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs' : 0 < s := hs.1
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hn _))]
    apply mul_le_of_le_one_right (by positivity)
    exact (H.bounds hs').2.trans (Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (mul_nonneg H.scale.le hs'.le)) (neg_nonpos.mpr H.shape.le))
  have hr : IntegrableOn (fun s => s^(p-1)*laplace η s) (Ioi 1) := by
    refine (((integrableOn_Ioi_rpow_iff (s := p-ν-1) one_pos).mpr
      (by linarith)).const_mul (c^(-ν))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' := zero_lt_one.trans (show 1 < s from hs)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hn _)),
      ← laplace_tail_power_factorization c ν p s H.scale hs',mul_rpow H.scale.le hs'.le]
    exact mul_le_mul_of_nonneg_left (H.upper_tail hs') (by positivity)
  have hu := hl.union hr
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hu
  exact hu

theorem inverse_first : Integrable (fun y => y⁻¹) η ↔ 1 < ν := by
  simpa only [Real.rpow_neg_one] using H.inverse_moment zero_le_one

end Transition

end
end LSV.Calibration.CIR
