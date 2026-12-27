/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ForcedFourierMode
import Foundations.Analysis.VolterraComparison

/-! Uniqueness of the weakly specified zero-trace Fourier modes. -/

open MeasureTheory Set intervalIntegral

namespace DufetelleMath.Analysis

/-- The continuous zero-trace integral solution of a forced Fourier mode is unique. -/
theorem eqOn_forcedFourierMode_of_integral_evolution (rate : ℂ) (f u : ℝ → ℂ) {T : ℝ}
    (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T)
    (hu : ContinuousOn u (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, u t = ∫ s in 0..t, rate * u s + f s) :
    EqOn u (forcedFourierMode rate f) (Icc 0 T) := by
  let v := forcedFourierMode rate f
  let n (t : ℝ) := ‖u t - v t‖
  let C := ‖rate‖
  have hC : 0 ≤ C := norm_nonneg _
  have hden : 0 < 1 + C := by linarith
  have hv := (forcedFourierMode_evolution rate f hT hf).2.1
  have hn : ContinuousOn n (Icc 0 T) := (hu.sub hv).norm
  have sub (t : ℝ) (ht : t ∈ Icc 0 T) : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) :
      u t - v t = ∫ s in 0..t, rate * (u s - v s) := by
    have iu : IntervalIntegrable u volume 0 t := (hu.mono (sub t ht)).intervalIntegrable
    have iv : IntervalIntegrable v volume 0 t := (hv.mono (sub t ht)).intervalIntegrable
    have ifSlice : IntervalIntegrable f volume 0 t := hf.mono_set (by rw [uIcc_of_le hT]; exact sub t ht)
    rw [he t ht, show v t = _ from forcedFourierMode_integral_evolution rate f hT hf t ht,
      ← integral_sub ((iu.const_mul rate).add ifSlice) ((iv.const_mul rate).add ifSlice)]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have hz := LSV.volterra_zero_of_short_interval_mass n (fun _ _ => C) T (1 + C)⁻¹ (C / (1 + C))
    hT (inv_pos.mpr hden) ((div_lt_one hden).mpr (by linarith)) (fun _ _ => norm_nonneg _)
    (isCompact_Icc.bddAbove_image hn) (fun _ _ _ _ => hC) (fun _ _ => intervalIntegrable_const)
    (fun t ht => ((continuousOn_const (c := C)).mul (hn.mono (sub t ht))).intervalIntegrable)
    (fun a t _ _ _ hle => by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hle hC).trans_eq (by simp only [div_eq_mul_inv, mul_comm]))
    (fun t ht => by
      change ‖u t - v t‖ ≤ _
      rw [hdiff t ht]
      exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans_eq
        (intervalIntegral.integral_congr (fun s _ => norm_mul _ _)))
  intro t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (hz t ht))

/-- Identifies the primitive and the derivative coordinate of a weakly
specified zero-trace forced mode with Duhamel's formula. -/
theorem forcedFourierMode_eq_of_ae_primitive (rate : ℂ) (f d : ℝ → ℂ) {T : ℝ}
    (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T) (hd : IntervalIntegrable d volume 0 T)
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), d t = rate * (∫ s in 0..t, d s) + f t) :
    EqOn (fun t => ∫ s in 0..t, d s) (forcedFourierMode rate f) (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), d t = rate * forcedFourierMode rate f t + f t) := by
  let u (t : ℝ) := ∫ s in 0..t, d s
  have hu : ContinuousOn u (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using continuousOn_primitive_interval' hd left_mem_uIcc
  have eq := eqOn_forcedFourierMode_of_integral_evolution rate f u hT hf hu (fun t ht => by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) he)
  exact ⟨eq, by
    filter_upwards [he, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t h ht
    rw [h, show (∫ s in 0..t, d s) = _ from eq (Ioc_subset_Icc_self ht)]⟩

end DufetelleMath.Analysis
