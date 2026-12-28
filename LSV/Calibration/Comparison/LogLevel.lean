/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-sided spectral gap for logarithmic levels
-/

open MeasureTheory Real Set

set_option autoImplicit false

namespace LSV.Calibration.Comparison.LogLevel

/-- Riccati multiplier for a free left endpoint. -/
theorem riccati {k x : ℝ} (hc : cos (k*x) ≠ 0) :
    HasDerivAt (fun t => -k * tan (k*t)) (-(k^2) - (-k * tan (k*x))^2) x := by
  have ht : 1 / cos (k*x)^2 = 1 + tan (k*x)^2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
    nlinarith [sin_sq_add_cos_sq (k*x)]
  have hd := ((hasDerivAt_tan hc).comp x ((hasDerivAt_id' x).const_mul k)).const_mul (-k)
  rw [ht] at hd
  convert hd using 1
  · rfl
  ring

/-- One-sided Poincare estimate with a subcritical frequency. -/
theorem one_sided_gap {L k : ℝ} (hL : 0 ≤ L) (hk : 0 < k) (hs : k * L < π / 2)
    {f p : ℝ → ℝ} (hd : ∀ x ∈ Icc 0 L, HasDerivAt f (p x) x)
    (hp : ContinuousOn p (Icc 0 L)) (hz : f L = 0) :
    k^2 * (∫ x in (0 : ℝ)..L, f x ^ 2) ≤ ∫ x in (0 : ℝ)..L, p x ^ 2 := by
  let r := fun x => -k * tan (k*x)
  have hr : ∀ x ∈ Icc 0 L, HasDerivAt r (-(k^2) - r x^2) x := by
    intro x hx
    apply riccati
    apply (cos_pos_of_mem_Ioo _).ne'
    exact ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) (mul_nonneg hk.le hx.1),
      (mul_le_mul_of_nonneg_left hx.2 hk.le).trans_lt hs⟩
  have hf : ContinuousOn f (Icc 0 L) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have rc : ContinuousOn r (Icc 0 L) := fun x hx => (hr x hx).continuousAt.continuousWithinAt
  let D := fun x => (-(k^2) - r x^2) * f x^2 + r x * (2 * f x * p x)
  have hi : IntervalIntegrable D volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL]
    unfold D
    fun_prop
  have he : (∫ x in (0 : ℝ)..L, D x) = r L * f L^2 - r 0 * f 0^2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    rw [uIcc_of_le hL]
    intro x hx
    simpa [D] using! (hr x hx).mul ((hd x hx).pow 2)
  have ip : IntervalIntegrable (fun x => p x ^ 2) volume 0 L := (hp.pow 2).intervalIntegrable_of_Icc (μ := volume) hL
  have iq : IntervalIntegrable (fun x => k^2 * f x ^ 2) volume 0 L := ((hf.pow 2).const_mul (k^2)).intervalIntegrable_of_Icc (μ := volume) hL
  have hu := intervalIntegral.integral_mono_on hL hi (ip.sub iq) (by
    intro x _
    simp only [D]
    nlinarith [sq_nonneg (p x - r x * f x)])
  simp only [intervalIntegral.integral_sub ip iq, intervalIntegral.integral_const_mul,
    he, hz, r, mul_zero, tan_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_mul, sub_zero] at hu
  linarith

/-- The transformed mixed product loses exactly one quarter of the mass. -/
theorem transformed_product (p f : ℝ) :
    (p + f / 2) * (p - f / 2) = p ^ 2 - f ^ 2 / 4 := by ring

/-- Uniform coercivity for one cut after reflection of the lower interval.
E is the derivative energy, F the squared norm and N the original energy. -/
theorem cut_gap {E F N k : ℝ} (hk : 1 / 2 < k) (hf : 0 ≤ F)
    (gap : k^2 * F ≤ E) (norm : N ≤ 2 * E + F / 2) :
    (4 * k^2 - 1) * N ≤ 16 * k^2 * (E - F / 4) := by
  have hp : 0 < 4 * k^2 - 1 := by nlinarith
  have hw : F ≤ 4 * E := by nlinarith [mul_nonneg hp.le hf]
  have hu : N ≤ 4 * E := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hu hp.le]

/-- A single frequency works for every cut of a logarithmic interval
shorter than pi. -/
theorem uniform_frequency {L : ℝ} (hL : 0 < L) (hs : L < π) :
    ∃ k : ℝ, 1 / 2 < k ∧ ∀ t ≤ L, k * t < π / 2 := by
  obtain ⟨k, hk, hu⟩ := exists_between (show 1 / 2 < π / 2 / L by
    rw [lt_div_iff₀ hL]
    linarith)
  exact ⟨k, hk, fun _ ht => (mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ k)).trans_lt
    ((lt_div_iff₀ hL).mp hu)⟩

end LSV.Calibration.Comparison.LogLevel
