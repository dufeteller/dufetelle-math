/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A smooth negative-part approximation with a bounded derivative. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Smooth approximation to the negative part, flat on the positive half-line. -/
noncomputable def smoothNegativePart (ε x : ℝ) : ℝ :=
  ∫ t in 0..(-x), Real.smoothTransition (t/ε)

theorem hasDerivAt_smoothNegativePart (ε x : ℝ) :
    HasDerivAt (smoothNegativePart ε) (-Real.smoothTransition ((-x)/ε)) x := by
  have hc : Continuous (fun t : ℝ => Real.smoothTransition (t/ε)) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  have he := (hc.integral_hasStrictDerivAt 0 (-x)).hasDerivAt
  have hn := (hasDerivAt_id x).neg
  have h := he.comp x hn
  change HasDerivAt (fun z : ℝ => ∫ t in 0..(-z), Real.smoothTransition (t/ε))
    (-Real.smoothTransition ((-x)/ε)) x
  simpa only [Function.comp_def,id_eq,mul_neg,mul_one] using h

/-- The regularization is smooth at the threshold and everywhere else. -/
theorem contDiff_smoothNegativePart (ε : ℝ) : ContDiff ℝ ∞ (smoothNegativePart ε) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (hasDerivAt_smoothNegativePart ε x).differentiableAt,?_⟩
  have he : deriv (smoothNegativePart ε) = fun x => -Real.smoothTransition ((-x)/ε) :=
    funext fun x => (hasDerivAt_smoothNegativePart ε x).deriv
  rw [he]
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.neg.div_const ε)).neg

/-- The derivative of the regularization has absolute value at most one. -/
theorem abs_deriv_smoothNegativePart_le (ε x : ℝ) : |deriv (smoothNegativePart ε) x| ≤ 1 := by
  rw [(hasDerivAt_smoothNegativePart ε x).deriv,abs_neg,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem smoothNegativePart_zero_of_nonneg {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    smoothNegativePart ε x = 0 := by
  rw [smoothNegativePart,intervalIntegral.integral_of_ge (neg_nonpos.mpr hx)]
  have he : (∫ t in Ioc (-x) 0, Real.smoothTransition (t/ε)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.2 hε.le)
  rw [he,neg_zero]

/-- The smoothing changes the negative part by at most the width of the
transition interval. -/
theorem smoothNegativePart_error {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ smoothNegativePart ε x ∧ smoothNegativePart ε x ≤ max 0 (-x) ∧
      max 0 (-x)-smoothNegativePart ε x ≤ ε := by
  by_cases hx : 0 ≤ x
  · have he := smoothNegativePart_zero_of_nonneg hε hx
    rw [he,max_eq_left (neg_nonpos.mpr hx),sub_zero]
    exact ⟨le_rfl,le_rfl,hε.le⟩
  have h₀ : 0 ≤ -x := by linarith
  have hc : Continuous (fun t : ℝ => Real.smoothTransition (t/ε)) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  have hn : 0 ≤ smoothNegativePart ε x := by
    apply intervalIntegral.integral_nonneg h₀
    exact fun _ _ => Real.smoothTransition.nonneg _
  have hb : smoothNegativePart ε x ≤ -x := by
    have H := intervalIntegral.integral_mono_on (μ := volume) h₀ (hc.intervalIntegrable 0 (-x)) (intervalIntegrable_const (c := (1 : ℝ)))
      fun t _ => Real.smoothTransition.le_one (t/ε)
    simpa only [smoothNegativePart,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using H
  refine ⟨hn,by simpa only [max_eq_right h₀] using hb,?_⟩
  rw [max_eq_right h₀]
  by_cases h : -x ≤ ε
  · linarith
  have h' : ε ≤ -x := le_of_not_ge h
  have htail : (∫ t in ε..(-x), Real.smoothTransition (t/ε)) = -x-ε := by
    rw [← show (∫ _ in ε..(-x), (1 : ℝ) ∂volume) = -x-ε by
      rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h'] at ht
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by simpa only [one_mul] using ht.1))
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε (-x))
  rw [htail] at hs
  have hi : 0 ≤ ∫ t in 0..ε, Real.smoothTransition (t/ε) :=
    intervalIntegral.integral_nonneg hε.le (fun _ _ => Real.smoothTransition.nonneg _)
  change -x-(∫ t in 0..(-x), Real.smoothTransition (t/ε)) ≤ ε
  linarith

end DufetelleMath.Analysis
