/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogApproximation
import LSV.Calibration.CIR.ScoreSummability

/-!
# A bound uniform over scalar targets sharing the same dyadic score estimate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

variable {T m j s : ℝ}


def fee (T m j K : ℝ) := 2^m*K*T^(m-j/2)

theorem slice_fee (h : V5.ScoreBands T j K f) (_ht : 0 < T)
    (hk : 0 ≤ K) (hm : 0 ≤ m) (hj : j/2 ≤ m)
    (hs : 0 < s) (hu : 2*s ≤ T) :
    (∫ t in Ioc s (2*s), ‖t^m*f t‖) ≤ fee T m j K*s := by
  obtain ⟨hi,hb⟩ := h _ hs hu
  have he : ∀ᵐ t ∂volume.restrict (Ioc s (2*s)), ‖t^m*f t‖ ≤ (2*s)^m*‖f t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h'
    have hp := hs.trans h'.1
    rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le m)]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow hp.le h'.2 hm) (norm_nonneg _)
  have hc := hi.norm.const_mul ((2*s)^m)
  have hF := hc.mono' ((measurable_id.pow_const m).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) he
  refine (integral_mono_ae hF.norm hc he).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  have hpow : s^m * s^(1-j/2) = s^(m-j/2) * s := by
    rw [← rpow_add hs,show m+(1-j/2) = m-j/2+1 by ring,rpow_add_one hs.ne']
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.le,
    show 2^m*s^m*(K*s^(1-j/2)) = 2^m*K*(s^m*s^(1-j/2)) by ring,hpow,← mul_assoc,fee]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hs.le (by linarith) (sub_nonneg.mpr hj)) (by positivity)) hs.le

theorem dyadic_fee (h : V5.ScoreBands T j K f) (ht : 0 < T)
    (hk : 0 ≤ K) (hm : 0 ≤ m) (hj : j/2 ≤ m) :
    Budget (volume.restrict (Ioc 0 T)) (fun t => t^m*f t) (fee T m j K*T) := by
  have hi := Fisher.powers h ht hm (by linarith)
  refine ⟨hi,(le_abs_self _).trans ((norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 T)) (fun t => t^m*f t)).trans ?_)⟩
  let g := fun t => ‖t^m*f t‖
  let u := fun n => T*radius n
  have hh (n : ℕ) : u n ∈ Ioc (0:ℝ) T :=
    ⟨mul_pos ht (radius_pos n),mul_le_of_le_one_right ht.le (radius_le n)⟩
  have hI : IntegrableOn g (Ioc 0 T) := hi.norm
  have hc : ContinuousOn (fun s => ∫ t in (0:ℝ)..s, g t) (Icc 0 T) := by
    rw [← uIcc_of_le ht.le]
    exact intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le ht.le,integrableOn_Icc_iff_integrableOn_Ioc]; exact hI)
  have hlim : Tendsto u atTop (𝓝[Icc 0 T] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [mul_zero] using! radius_limit.const_mul T,
      Eventually.of_forall fun i => Ioc_subset_Icc_self (hh i)⟩
  have hv := (hc 0 (left_mem_Icc.mpr ht.le)).tendsto.comp hlim
  have hd (s : ℝ) (hs : s ∈ Ioc (0:ℝ) T) : IntervalIntegrable g volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr
      (hI.mono_set (Ioc_subset_Ioc le_rfl hs.2))
  have he (n : ℕ) : (∫ t in (0:ℝ)..T, g t) - (∫ t in (0:ℝ)..u n, g t) ≤
      fee T m j K*(T-u n) := by
    induction n with
    | zero => simp [u,radius]
    | succ n ih =>
      have hw : u n = 2*u (n+1) := by unfold u; rw [radius_next]; ring
      have ho : u (n+1) ≤ u n := by linarith [(hh (n+1)).1]
      have h' := slice_fee h ht hk hm hj (hh (n+1)).1 (hw ▸ (hh n).2)
      rw [← hw] at h'
      have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le ho).mpr
        (hI.mono_set (Ioc_subset_Ioc (hh (n+1)).1.le (hh n).2))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hd _ (hh (n+1))) hi',
        intervalIntegral.integral_of_le ho] at ih
      change (∫ t in Ioc (u (n+1)) (u n), g t) ≤ _ at h'
      linarith only [ih,h',congrArg (fee T m j K * ·) hw]
  have hu := (tendsto_const_nhds (x := (∫ t in (0:ℝ)..T, g t))).sub hv
  have hn := (tendsto_const_nhds (x := T)).sub (tendsto_nhdsWithin_iff.mp hlim).1
  have hx := le_of_tendsto_of_tendsto hu (hn.const_mul (fee T m j K)) (Eventually.of_forall he)
  simpa only [intervalIntegral.integral_same,sub_zero,intervalIntegral.integral_of_le ht.le] using! hx

end LogApprox
end
end LSV.Calibration.CIR
