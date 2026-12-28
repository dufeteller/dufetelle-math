/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.RelativeCalibrationFlux
import Mathlib.Analysis.Real.Sqrt

/-! Relative square-root compensation for the mixed flux of V13, Lemma 2.1. -/

open MeasureTheory

namespace DufetelleMath.MathematicalFinance.RelativeFlux

private theorem abs_sqrt_sub_one_le {q : ℝ} (hq : 0 ≤ q) : |√q - 1| ≤ |q - 1| := by
  have he : (√q - 1) * (√q + 1) = q - 1 := by
    nlinarith [Real.sq_sqrt hq]
  rw [← he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √q + 1)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (show (1 : ℝ) ≤ √q + 1 by linarith [Real.sqrt_nonneg q]) (abs_nonneg (√q - 1))

private theorem abs_sqrt_remainder_eq {q : ℝ} (hq : 0 ≤ q) :
    |√q - 1 - (q - 1) / 2| = |√q - 1| ^ 2 / 2 := by
  have he : √q - 1 - (q - 1) / 2 = -((√q - 1) ^ 2 / 2) := by
    nlinarith [Real.sq_sqrt hq]
  rw [he, abs_neg, abs_of_nonneg (by positivity), sq_abs]

/-- The factor `(1 + u)` times the square root of the reduced quotient is
close to the reference plus its relative derivative, uniformly on bounded
perturbations. No lower bound on the unnormalized moment is needed. -/
theorem relativeCrossQuotient_remainder {e a b c u j : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1 / 16)
    (ha : |a| ≤ e) (hb : |b| ≤ 2 * e) (hc : |c| ≤ e ^ 2) (hu : |u| ≤ e) (hj : |j| ≤ e) :
    |(1 + u) * √((1 + a) * (1 + j) / (1 + b + c)) -
      (1 + u + (a + j - b) / 2)| ≤ 40 * e ^ 2 := by
  let q := (1 + a) * (1 + j) / (1 + b + c)
  let l := a + j - b
  have hl : |l| ≤ 4 * e := by
    have hl₀ := abs_sub (a + j) b
    have hl₁ := abs_add_le a j
    dsimp [l]
    linarith
  have hr : |q - (1 + l)| ≤ 32 * e ^ 2 := by
    simpa [q, l] using relativeQuotient_remainder (u := 0) he hsmall ha hb hc (by simpa using he) hj
  have hsmall' : e ^ 2 ≤ e / 16 := by
    nlinarith [mul_nonneg he (sub_nonneg.mpr hsmall)]
  have hδ : |q - 1| ≤ 6 * e := by
    rw [show q - 1 = q - (1 + l) + l by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hq : 0 ≤ q := by linarith [(abs_le.mp hδ).1]
  have hroot : |√q - 1| ≤ 6 * e := (abs_sqrt_sub_one_le hq).trans hδ
  have hsquare : |√q - 1| ^ 2 ≤ (6 * e) ^ 2 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg (√q - 1)) hroot]
  have hrel : |√q - 1 - l / 2| ≤ 34 * e ^ 2 := by
    rw [show √q - 1 - l / 2 = (√q - 1 - (q - 1) / 2) + (q - (1 + l)) / 2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sqrt_remainder_eq hq, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have huΔ : |u * (√q - 1)| ≤ 6 * e ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hu hroot (abs_nonneg _) he).trans_eq (by ring)
  change |(1 + u) * √q - (1 + u + l / 2)| ≤ _
  rw [show (1 + u) * √q - (1 + u + l / 2) = √q - 1 - l / 2 + u * (√q - 1) by ring]
  exact (abs_add_le _ _).trans (by linarith)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The mixed flux appearing in the off-diagonal diffusion coefficient. -/
noncomputable def crossFlux (density weighted : Ω → ℝ) (x : Ω) : ℝ :=
  √(flux μ density weighted x * density x)

/-- The relative first-order term for the mixed flux. -/
noncomputable def crossLinearRatio (density weighted u j : Ω → ℝ) (x : Ω) : ℝ :=
  u x + (mean μ density u + j x - mean μ weighted (u + j)) / 2

/-- Actual mixed flux remainder after subtracting the first-order term. -/
noncomputable def crossRemainder (p w u j : Ω → ℝ) (x : Ω) : ℝ :=
  crossFlux μ (fun y => p y * (1 + u y)) (fun y => w y * ((1 + u y) * (1 + j y))) x -
    crossFlux μ p w x * (1 + crossLinearRatio μ p w u j x)

/-- The weighted relative Taylor estimate for the actual mixed flux on one fibre. -/
theorem crossRemainder_bound {p w u j : Ω → ℝ} {e : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1 / 16)
    (hp : Integrable p μ) (hw : Integrable w μ) (hpn : ∀ᵐ x ∂μ, 0 ≤ p x) (hwn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hq : 0 < ∫ x, p x ∂μ) (hA : 0 < ∫ x, w x ∂μ)
    (hu : AEStronglyMeasurable u μ) (hj : AEStronglyMeasurable j μ)
    (huB : ∀ᵐ x ∂μ, |u x| ≤ e) (hjB : ∀ᵐ x ∂μ, |j x| ≤ e) :
    ∀ᵐ x ∂μ, |crossRemainder μ p w u j x| ≤ 40 * e ^ 2 * crossFlux μ p w x := by
  obtain ⟨ha, hb, hc, hnew⟩ :=
    flux_relative_eq_and_bounds μ he hsmall hp hw hpn hwn hq hA hu hj huB hjB
  filter_upwards [hpn, hwn, huB, hjB] with x hpx hwx hux hjx
  let Q := (1 + mean μ p u) * (1 + j x) / (1 + mean μ w (u + j) + mean μ w (u * j))
  have hscale : 0 ≤ 1 + u x := by linarith [(abs_le.mp hux).1]
  have hprod : 0 ≤ flux μ p w x * p x :=
    mul_nonneg (mul_nonneg (div_nonneg hq.le hA.le) hwx) hpx
  have hfactor :
      crossFlux μ (fun y => p y * (1 + u y)) (fun y => w y * ((1 + u y) * (1 + j y))) x =
        crossFlux μ p w x * ((1 + u x) * √Q) := by
    simp only [crossFlux, hnew x]
    rw [show flux μ p w x *
        ((1 + mean μ p u) * (1 + u x) * (1 + j x) /
          (1 + mean μ w (u + j) + mean μ w (u * j))) * (p x * (1 + u x)) =
        (flux μ p w x * p x) * ((1 + u x) ^ 2 * Q) by
          dsimp [Q]
          simp only [div_eq_mul_inv]
          ring]
    rw [Real.sqrt_mul hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hscale]
  have hG : 0 ≤ crossFlux μ p w x := Real.sqrt_nonneg _
  rw [crossRemainder, hfactor, ← mul_sub, abs_mul, abs_of_nonneg hG, mul_comm (40 * e ^ 2)]
  apply mul_le_mul_of_nonneg_left _ hG
  simpa only [crossLinearRatio, Q, ← add_assoc] using
    relativeCrossQuotient_remainder he hsmall ha hb hc hux hjx

private theorem crossFlux_measurable {p w : Ω → ℝ} (hp : AEStronglyMeasurable p μ)
    (hw : AEStronglyMeasurable w μ) : AEStronglyMeasurable (crossFlux μ p w) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable ((hw.const_mul _).mul hp)

/-- The geometric mean of the reference flux and density is integrable and
has mass at most the density mass. -/
theorem integral_crossFlux_le_mass {p w : Ω → ℝ} (hp : Integrable p μ) (hw : Integrable w μ)
    (hpn : ∀ᵐ x ∂μ, 0 ≤ p x) (hwn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hq : 0 ≤ ∫ x, p x ∂μ) (hA : 0 < ∫ x, w x ∂μ) :
    Integrable (crossFlux μ p w) μ ∧ (∫ x, crossFlux μ p w x ∂μ) ≤ ∫ x, p x ∂μ := by
  have hF : Integrable (flux μ p w) μ := hw.const_mul _
  have hsum : Integrable (fun x => (1 / 2 : ℝ) * (flux μ p w x + p x)) μ :=
    (hF.add hp).const_mul _
  have hbound : ∀ᵐ x ∂μ, crossFlux μ p w x ≤ (1 / 2 : ℝ) * (flux μ p w x + p x) := by
    filter_upwards [hpn, hwn] with x hpx hwx
    have hFx : 0 ≤ flux μ p w x := mul_nonneg (div_nonneg hq hA.le) hwx
    unfold crossFlux
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (flux μ p w x - p x)]⟩
  have hi := hsum.mono' (crossFlux_measurable μ hp.aestronglyMeasurable hw.aestronglyMeasurable)
    (by simpa only [Real.norm_eq_abs, crossFlux, abs_of_nonneg (Real.sqrt_nonneg _)] using hbound)
  refine ⟨hi, (integral_mono_ae hi hsum hbound).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hF hp, integral_flux μ p w hA.ne']
  ring

/-- The mixed flux remainder is integrable with a quadratic bound in the
original mass, independent of the lower size of the reference moment. -/
theorem integral_crossRemainder {p w u j : Ω → ℝ} {e : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1 / 16)
    (hp : Integrable p μ) (hw : Integrable w μ) (hpn : ∀ᵐ x ∂μ, 0 ≤ p x) (hwn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hq : 0 < ∫ x, p x ∂μ) (hA : 0 < ∫ x, w x ∂μ)
    (hu : AEStronglyMeasurable u μ) (hj : AEStronglyMeasurable j μ)
    (huB : ∀ᵐ x ∂μ, |u x| ≤ e) (hjB : ∀ᵐ x ∂μ, |j x| ≤ e) :
    Integrable (crossRemainder μ p w u j) μ ∧
      (∫ x, |crossRemainder μ p w u j x| ∂μ) ≤ 40 * e ^ 2 * ∫ x, p x ∂μ := by
  have huf : AEStronglyMeasurable (fun x => 1 + u x) μ := aestronglyMeasurable_const.add hu
  have hjf : AEStronglyMeasurable (fun x => 1 + j x) μ := aestronglyMeasurable_const.add hj
  have hnew := crossFlux_measurable μ (hp.aestronglyMeasurable.mul huf)
    (hw.aestronglyMeasurable.mul (huf.mul hjf))
  have hlinear : AEStronglyMeasurable (crossLinearRatio μ p w u j) μ :=
    hu.add (((aestronglyMeasurable_const.add hj).sub aestronglyMeasurable_const).mul_const (2 : ℝ)⁻¹)
  obtain ⟨hF, hmass⟩ := integral_crossFlux_le_mass μ hp hw hpn hwn hq.le hA
  have hm : AEStronglyMeasurable (crossRemainder μ p w u j) μ :=
    hnew.sub (hF.aestronglyMeasurable.mul (aestronglyMeasurable_const.add hlinear))
  have hb := crossRemainder_bound μ he hsmall hp hw hpn hwn hq hA hu hj huB hjB
  have hcontrol := hF.const_mul (40 * e ^ 2)
  have hi := hcontrol.mono' hm (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hi, (integral_mono_ae hi.abs hcontrol hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hmass (by positivity)

end DufetelleMath.MathematicalFinance.RelativeFlux
