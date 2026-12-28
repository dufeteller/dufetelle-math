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


/-!
# Cumulative level metric for the frozen flux

The base measure in the application is logarithmic level measure.
-/

open MeasureTheory

set_option autoImplicit false

namespace LSV.Calibration.Comparison.LevelMetric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The integrated absolute tangent costs the logarithmic length. -/
theorem mass_sq {k : Ω → ℝ} (hk : Integrable k μ)
    (hi : Integrable (fun y => k y ^ 2) μ) {L : ℝ}
    (hL : (∫ _ : Ω, (1 : ℝ) ∂μ) = L) (hp : 0 < L) :
    (∫ y, |k y| ∂μ) ^ 2 ≤ L * ∫ y, k y ^ 2 ∂μ := by
  let S := ∫ y, |k y| ∂μ
  have h := integral_mono ((hk.abs).const_mul (2 * L * S))
    ((hi.const_mul (L ^ 2)).add ((integrable_const (1 : ℝ)).const_mul (S ^ 2))) (by
      intro y
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (L * |k y| - S), sq_abs (k y),
        congrArg (fun r => L ^ 2 * r) (sq_abs (k y))])
  simp only [Pi.add_apply, integral_add (hi.const_mul (L ^ 2))
    ((integrable_const (1 : ℝ)).const_mul (S ^ 2)), integral_const_mul, hL] at h
  apply le_of_mul_le_mul_left _ hp
  dsimp [S] at *
  nlinarith

/-- Secant coercivity after the triangular integral is evaluated.
Here k is level times the CDF difference and H is the second tilted CDF. -/
theorem cdf_coercivity {k H : Ω → ℝ} (hk : Integrable k μ)
    (hi : Integrable (fun y => k y ^ 2) μ)
    (hH : ∀ᵐ y ∂μ, H y ∈ Set.Icc (0 : ℝ) 1)
    (hj : Integrable (fun y => (2 * H y - 1) * k y) μ)
    {L M pairing : ℝ} (hL : (∫ _ : Ω, (1 : ℝ) ∂μ) = L) (hp : 0 < L)
    (identity : 2 * M * pairing = 2 * (∫ y, k y ^ 2 ∂μ) +
      (∫ y, k y ∂μ) * (∫ y, (2 * H y - 1) * k y ∂μ)) :
    (2 - L) * (∫ y, k y ^ 2 ∂μ) ≤ 2 * M * pairing := by
  have ha : |∫ y, k y ∂μ| ≤ ∫ y, |k y| ∂μ := by
    simpa using norm_integral_le_integral_norm (μ := μ) k
  have hb : |∫ y, (2 * H y - 1) * k y ∂μ| ≤ ∫ y, |k y| ∂μ := by
    refine (show _ ≤ ∫ y, |(2 * H y - 1) * k y| ∂μ by
      simpa using norm_integral_le_integral_norm (μ := μ)
        (fun y => (2 * H y - 1) * k y)).trans ?_
    apply integral_mono_ae hj.abs hk.abs
    filter_upwards [hH] with y hy
    rw [abs_mul]
    have hu : |2 * H y - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (one_mul _).le
  have h := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [← abs_mul, ← sq] at h
  have hw := (abs_le.mp (h.trans (mass_sq hk hi hL hp))).1
  linarith

/-- The time cutoff term and the spatial cutoff error in the
time-averaged energy estimate. -/
theorem absorb_cutoff {c X E B Y : ℝ} (hc : 0 < c) (hX : 0 ≤ X)
    (balance : c * X ≤ E + B) (hB : B ^ 2 ≤ X * Y) (hY : 0 ≤ Y) :
    c ^ 2 * X ≤ 2 * c * E + Y := by
  by_cases hx : X ≤ 0
  · have hb : B = 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hY]
    have he : 0 ≤ E := by nlinarith
    rw [le_antisymm hx hX, mul_zero]
    positivity
  · have h := sq_nonneg (c * X - B)
    have hu : 2 * c * B ≤ c ^ 2 * X + Y := by
      apply le_of_mul_le_mul_left _ (lt_of_not_ge hx)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left balance hc.le]

end LSV.Calibration.Comparison.LevelMetric
