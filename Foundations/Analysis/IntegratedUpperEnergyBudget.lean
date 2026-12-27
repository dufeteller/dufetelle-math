/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.IntegratedDissipativeEnergy

/-! A Gronwall budget from an integrated upper energy inequality. -/

open MeasureTheory Set
open scoped Interval

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- An integrated upper energy inequality gives a uniform trace bound and
an accumulated dissipation bound, including a nonzero initial energy. -/
theorem dissipative_energy_bounds_of_integrated_upper {T k B : ℝ} (hT : 0 ≤ T) (hk : 0 ≤ k)
    (hB : 0 ≤ B) (E D : ℝ → ℝ) (hE : Continuous E)
    (hnE : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hnD : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ D t)
    (hbalance : ∀ t ∈ Icc 0 T, E t + (∫ s in 0..t, D s) ≤ B+k*(∫ s in 0..t, E s)) :
    (∀ t ∈ Icc 0 T, E t ≤ B*Real.exp (k*T)) ∧
      (∫ t in 0..T, D t) ≤ B*(1+k*T*Real.exp (k*T)) := by
  let Q (t : ℝ) := B+k*(∫ s in 0..t, E s)
  have hQ (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ Q t := by
    have hpos : 0 ≤ ∫ s in 0..t, D s := by
      rw [intervalIntegral.integral_of_le ht.1]
      exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)) hnD)
    exact (le_add_of_nonneg_right hpos).trans (hbalance t ht)
  have cQ : Continuous Q := continuous_const.add (continuous_const.mul
    (intervalIntegral.differentiable_integral_of_continuous hE).continuous)
  have hdiff (t : ℝ) : HasDerivAt Q (k*E t) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hE.intervalIntegrable 0 t)
      hE.aestronglyMeasurable.stronglyMeasurableAtFilter hE.continuousAt).const_mul k).const_add B
  have hstep := dissipative_energy_le hT Q (fun _ => 0) (fun _ => 0) hk le_rfl le_rfl
    cQ.continuousOn continuousOn_const continuousOn_const (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun t ht => ⟨k*E t,hdiff t,by
      simpa only [mul_zero,add_zero] using mul_le_mul_of_nonneg_left (hQ t (Ioo_subset_Icc_self ht)) hk⟩)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ B*Real.exp (k*T) := by
    have hQt : Q t ≤ B*Real.exp (k*t) := by simpa [Q,mul_comm] using hstep t ht
    exact (hQ t ht).trans (hQt.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)) hB))
  refine ⟨hbound,?_⟩
  have hsum : (∫ s in 0..T, E s) ≤ T*(B*Real.exp (k*T)) := by
    have ic : IntervalIntegrable (fun _ : ℝ => B*Real.exp (k*T)) volume 0 T :=
      continuous_const.intervalIntegrable 0 T
    have h := intervalIntegral.integral_mono_on hT (hE.intervalIntegrable 0 T) ic hbound
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using h
  have h := hbalance T (right_mem_Icc.mpr hT)
  have he := hnE T (right_mem_Icc.mpr hT)
  have hi := mul_le_mul_of_nonneg_left hsum hk
  nlinarith only [h,he,hi]

end DufetelleMath.Analysis
