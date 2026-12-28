/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact variations and relative quadratic estimates for the calibrated fibre flux.

This file implements V13, equation (2) and the integrated remainder estimate of Lemma 2.1.
The normalized weights are given by actual measure integrals.
-/

open MeasureTheory

namespace DufetelleMath.MathematicalFinance.RelativeFlux

private theorem abs_mul_bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)

/-- Small relative perturbations keep the normalized moment denominator positive. -/
theorem moment_denominator_ge_half {e b c : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1 / 16)
    (hb : |b| ≤ 2 * e) (hc : |c| ≤ e ^ 2) : 1 / 2 ≤ 1 + b + c := by
  have h₁ := (abs_le.mp hb).1
  have h₂ := (abs_le.mp hc).1
  have hs : e ^ 2 ≤ e := by nlinarith [mul_nonneg he (show 0 ≤ 1 - e by linarith)]
  linarith

/-- The moment ratios of the two relative perturbations have a quadratic
remainder with a uniform constant, independent of the original moment. -/
theorem relativeQuotient_remainder {e a b c u j : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1 / 16)
    (ha : |a| ≤ e) (hb : |b| ≤ 2 * e) (hc : |c| ≤ e ^ 2) (hu : |u| ≤ e) (hj : |j| ≤ e) :
    |(1 + a) * (1 + u) * (1 + j) / (1 + b + c) - (1 + (a + u + j - b))| ≤ 32 * e ^ 2 := by
  let l := a + u + j - b
  have hden := moment_denominator_ge_half he hsmall hb hc
  have hdpos : 0 < 1 + b + c := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hden
  have hl : |l| ≤ 5 * e := by
    have h : |l| ≤ |a + u + j| + |b| := abs_sub _ _
    have hau : |a + u| ≤ |a| + |u| := abs_add_le _ _
    have hauj : |a + u + j| ≤ |a + u| + |j| := abs_add_le _ _
    linarith
  have h1l : |1 + l| ≤ 2 := by
    have h := abs_add_le (1 : ℝ) l
    rw [abs_one] at h
    linarith
  have hn₂ : |a * u + a * j + u * j| ≤ 3 * e ^ 2 := by
    have h := abs_add_le (a * u + a * j) (u * j)
    have h' := abs_add_le (a * u) (a * j)
    nlinarith [abs_mul_bound ha hu, abs_mul_bound ha hj, abs_mul_bound hu hj]
  have hn₃ : |a * u * j| ≤ e ^ 2 := by
    have h := abs_mul_bound (abs_mul_bound ha hu) hj
    exact h.trans (by nlinarith [mul_nonneg (sq_nonneg e) (show 0 ≤ 1 - e by linarith)])
  have hn_b : |b * l| ≤ 10 * e ^ 2 := (abs_mul_bound hb hl).trans_eq (by ring)
  have hn_c : |c * (1 + l)| ≤ 2 * e ^ 2 := (abs_mul_bound hc h1l).trans_eq (by ring)
  let n := (1 + a) * (1 + u) * (1 + j) - (1 + b + c) * (1 + l)
  have hnum : |n| ≤ 16 * e ^ 2 := by
    have h : n = (a * u + a * j + u * j) + a * u * j - b * l - c * (1 + l) := by
      dsimp [n, l]
      ring
    rw [h]
    let t := a * u + a * j + u * j
    have h₁ := abs_add_le t (a * u * j)
    have h₂ := abs_sub (t + a * u * j) (b * l)
    have h₃ := abs_sub (t + a * u * j - b * l) (c * (1 + l))
    dsimp [t] at h₁ h₂ h₃
    linarith
  change |(1 + a) * (1 + u) * (1 + j) / (1 + b + c) - (1 + l)| ≤ _
  rw [show (1 + a) * (1 + u) * (1 + j) / (1 + b + c) - (1 + l) = n / (1 + b + c) by
    dsimp [n]
    field_simp [hdpos.ne']]
  rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
  exact hnum.trans (by nlinarith [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr hden)])

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Expectation with respect to the normalized weight. -/
noncomputable def mean (weight observable : Ω → ℝ) : ℝ :=
  (∫ x, weight x * observable x ∂μ) / ∫ x, weight x ∂μ

/-- The factor flux, with `weighted` representing variance times density. -/
noncomputable def flux (density weighted : Ω → ℝ) (x : Ω) : ℝ :=
  ((∫ y, density y ∂μ) / ∫ y, weighted y ∂μ) * weighted x

/-- The first variation divided by the reference flux in the relative coordinates. -/
noncomputable def linearRatio (density weighted u j : Ω → ℝ) (x : Ω) : ℝ :=
  mean μ density u + u x + j x - mean μ weighted (u + j)

/-- The calibrated flux has the same mass as the original factor density. -/
theorem integral_flux (density weighted : Ω → ℝ) (ha : (∫ y, weighted y ∂μ) ≠ 0) :
    ∫ x, flux μ density weighted x ∂μ = ∫ x, density x ∂μ := by
  simp [flux, integral_const_mul, div_mul_cancel₀ _ ha]

/-- A positive scalar change in the variance factor cancels from the exact flux. -/
theorem flux_scale_weighted (density weighted : Ω → ℝ) {a : ℝ} (ha : a ≠ 0) (x : Ω) :
    flux μ density (fun y => a * weighted y) x = flux μ density weighted x := by
  simp only [flux, integral_const_mul]
  rw [← mul_assoc, div_mul_eq_mul_div, mul_comm (∫ y, density y ∂μ) a, mul_div_mul_left _ _ ha]

private theorem integrable_weight_mul {w g : Ω → ℝ} {a : ℝ} (hw : Integrable w μ)
    (hg : AEStronglyMeasurable g μ) (ha : ∀ᵐ x ∂μ, |g x| ≤ a) :
    Integrable (fun x => w x * g x) μ :=
  hw.mul_bdd hg (by simpa only [Real.norm_eq_abs] using ha)

/-- The average against a normalized nonnegative weight preserves uniform bounds. -/
theorem abs_mean_le {w g : Ω → ℝ} {a : ℝ} (hw : Integrable w μ) (hwn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hwpos : 0 < ∫ x, w x ∂μ) (hg : AEStronglyMeasurable g μ) (ha : ∀ᵐ x ∂μ, |g x| ≤ a) :
    |mean μ w g| ≤ a := by
  have hwg := integrable_weight_mul μ hw hg ha
  have hpoint : ∀ᵐ x ∂μ, |w x * g x| ≤ a * w x := by
    filter_upwards [hwn, ha] with x hx hxa
    rw [abs_mul, abs_of_nonneg hx, mul_comm a]
    exact mul_le_mul_of_nonneg_left hxa hx
  simp only [mean, abs_div, abs_of_pos hwpos]
  rw [div_le_iff₀ hwpos, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hwg.abs (hw.const_mul a) hpoint)

private theorem integral_weight_mul {w g : Ω → ℝ} {a : ℝ} (hw : Integrable w μ)
    (hg : AEStronglyMeasurable g μ) (ha : ∀ᵐ x ∂μ, |g x| ≤ a) :
    (∫ x, w x * (1 + g x) ∂μ) = (∫ x, w x ∂μ) + ∫ x, w x * g x ∂μ := by
  simp_rw [mul_add, mul_one]
  exact integral_add hw (integrable_weight_mul μ hw hg ha)

private theorem mean_add {w g h : Ω → ℝ} {a b : ℝ} (hw : Integrable w μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (ha : ∀ᵐ x ∂μ, |g x| ≤ a) (hb : ∀ᵐ x ∂μ, |h x| ≤ b) :
    mean μ w (g + h) = mean μ w g + mean μ w h := by
  simp only [mean, Pi.add_apply, mul_add, integral_add (integrable_weight_mul μ hw hg ha)
    (integrable_weight_mul μ hw hh hb), add_div]

/-- The perturbed flux factors through the normalized density and moment averages.
The three averages are bounded in terms of the relative perturbation size. -/
theorem flux_relative_eq_and_bounds {p w u j : Ω → ℝ} {e : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1 / 16)
    (hp : Integrable p μ) (hw : Integrable w μ) (hpn : ∀ᵐ x ∂μ, 0 ≤ p x) (hwn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hq : 0 < ∫ x, p x ∂μ) (hA : 0 < ∫ x, w x ∂μ)
    (hu : AEStronglyMeasurable u μ) (hj : AEStronglyMeasurable j μ)
    (huB : ∀ᵐ x ∂μ, |u x| ≤ e) (hjB : ∀ᵐ x ∂μ, |j x| ≤ e) :
    let a := mean μ p u
    let b := mean μ w (u + j)
    let c := mean μ w (u * j)
    |a| ≤ e ∧ |b| ≤ 2 * e ∧ |c| ≤ e ^ 2 ∧
      ∀ x, flux μ (fun y => p y * (1 + u y)) (fun y => w y * ((1 + u y) * (1 + j y))) x =
        flux μ p w x * ((1 + a) * (1 + u x) * (1 + j x) / (1 + b + c)) := by
  let a := mean μ p u
  let b := mean μ w (u + j)
  let c := mean μ w (u * j)
  have huv : ∀ᵐ x ∂μ, |(u + j) x| ≤ 2 * e := by
    filter_upwards [huB, hjB] with x hx hy
    exact (abs_add_le (u x) (j x)).trans (by linarith)
  have huv' : ∀ᵐ x ∂μ, |(u * j) x| ≤ e ^ 2 := by
    filter_upwards [huB, hjB] with x hx hy
    change |u x * j x| ≤ e ^ 2
    rw [abs_mul, pow_two]
    exact mul_le_mul hx hy (abs_nonneg _) he
  have ha := abs_mean_le μ hp hpn hq hu huB
  have hb := abs_mean_le μ hw hwn hA (hu.add hj) huv
  have hc := abs_mean_le μ hw hwn hA (hu.mul hj) huv'
  have hden := moment_denominator_ge_half he hsmall hb hc
  have hD : 0 < 1 + b + c := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hden
  have hp' : (∫ x, p x * (1 + u x) ∂μ) = (∫ x, p x ∂μ) * (1 + a) := by
    rw [integral_weight_mul μ hp hu huB]
    dsimp [a, mean]
    field_simp [hq.ne']
  have hm : ∀ᵐ x ∂μ, |((u + j) + u * j) x| ≤ 2 * e + e ^ 2 := by
    filter_upwards [huv, huv'] with x hx hy
    exact (abs_add_le ((u + j) x) ((u * j) x)).trans (add_le_add hx hy)
  have hw' : (∫ x, w x * ((1 + u x) * (1 + j x)) ∂μ) = (∫ x, w x ∂μ) * (1 + b + c) := by
    have heq : (fun x => w x * ((1 + u x) * (1 + j x))) =
        fun x => w x * (1 + ((u + j) + u * j) x) := by
      funext x
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    rw [heq, integral_weight_mul μ hw ((hu.add hj).add (hu.mul hj)) hm]
    have he' := mean_add μ hw (hu.add hj) (hu.mul hj) huv huv'
    change mean μ w (u + j + u * j) = b + c at he'
    have hmul := (div_eq_iff hA.ne').mp he'
    rw [hmul]
    ring
  refine ⟨ha, hb, hc, fun x => ?_⟩
  simp only [flux, hp', hw']
  field_simp [hA.ne', hD.ne']
  dsimp [a, b, c]
  ring

/-- Relative perturbations of density and variance preserve the fibrewise quadratic
remainder, without a lower bound on the reference ratio of moment to mass. -/
theorem flux_relative_remainder {p w u j : Ω → ℝ} {e : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1 / 16)
    (hp : Integrable p μ) (hw : Integrable w μ) (hpn : ∀ᵐ x ∂μ, 0 ≤ p x) (hwn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hq : 0 < ∫ x, p x ∂μ) (hA : 0 < ∫ x, w x ∂μ)
    (hu : AEStronglyMeasurable u μ) (hj : AEStronglyMeasurable j μ)
    (huB : ∀ᵐ x ∂μ, |u x| ≤ e) (hjB : ∀ᵐ x ∂μ, |j x| ≤ e) :
    ∀ᵐ x ∂μ,
      |flux μ (fun y => p y * (1 + u y)) (fun y => w y * ((1 + u y) * (1 + j y))) x -
        flux μ p w x * (1 + linearRatio μ p w u j x)| ≤ 32 * e ^ 2 * flux μ p w x := by
  obtain ⟨ha, hb, hc, hnew⟩ :=
    flux_relative_eq_and_bounds μ he hsmall hp hw hpn hwn hq hA hu hj huB hjB
  filter_upwards [hwn, huB, hjB] with x hx hux hjx
  have horig : 0 ≤ flux μ p w x := mul_nonneg (div_nonneg hq.le hA.le) hx
  rw [hnew x, linearRatio, ← mul_sub, abs_mul, abs_of_nonneg horig, mul_comm (32 * e ^ 2)]
  exact mul_le_mul_of_nonneg_left (relativeQuotient_remainder he hsmall ha hb hc hux hjx) horig

/-- Actual remainder after applying the linear term in the relative coordinates. -/
noncomputable def relativeRemainder (p w u j : Ω → ℝ) (x : Ω) : ℝ :=
  flux μ (fun y => p y * (1 + u y)) (fun y => w y * ((1 + u y) * (1 + j y))) x -
    flux μ p w x * (1 + linearRatio μ p w u j x)

/-- The integrated absolute remainder costs at most the reference mass times a
quadratic error. The bound strengthens the fibrewise constant in Lemma 2.1. -/
theorem integral_relativeRemainder {p w u j : Ω → ℝ} {e : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1 / 16)
    (hp : Integrable p μ) (hw : Integrable w μ) (hpn : ∀ᵐ x ∂μ, 0 ≤ p x) (hwn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hq : 0 < ∫ x, p x ∂μ) (hA : 0 < ∫ x, w x ∂μ)
    (hu : AEStronglyMeasurable u μ) (hj : AEStronglyMeasurable j μ)
    (huB : ∀ᵐ x ∂μ, |u x| ≤ e) (hjB : ∀ᵐ x ∂μ, |j x| ≤ e) :
    Integrable (relativeRemainder μ p w u j) μ ∧
      (∫ x, |relativeRemainder μ p w u j x| ∂μ) ≤ 32 * e ^ 2 * ∫ x, p x ∂μ := by
  have hwmeas := hw.aestronglyMeasurable
  have huf : AEStronglyMeasurable (fun x => 1 + u x) μ := aestronglyMeasurable_const.add hu
  have hjf : AEStronglyMeasurable (fun x => 1 + j x) μ := aestronglyMeasurable_const.add hj
  have hnew : AEStronglyMeasurable
      (flux μ (fun y => p y * (1 + u y)) (fun y => w y * ((1 + u y) * (1 + j y)))) μ :=
    (hwmeas.mul (huf.mul hjf)).const_mul _
  have hlinear : AEStronglyMeasurable (linearRatio μ p w u j) μ :=
    ((aestronglyMeasurable_const.add hu).add hj).sub aestronglyMeasurable_const
  have hflux : Integrable (flux μ p w) μ := hw.const_mul _
  have hR : AEStronglyMeasurable (relativeRemainder μ p w u j) μ :=
    hnew.sub (hflux.aestronglyMeasurable.mul (aestronglyMeasurable_const.add hlinear))
  have hb : ∀ᵐ x ∂μ, |relativeRemainder μ p w u j x| ≤ 32 * e ^ 2 * flux μ p w x :=
    flux_relative_remainder μ he hsmall hp hw hpn hwn hq hA hu hj huB hjB
  have hcontrol := hflux.const_mul (32 * e ^ 2)
  have hi := hcontrol.mono' hR (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hi, (integral_mono_ae hi.abs hcontrol hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_flux μ p w hA.ne']

/-- Vary the unweighted density in direction `r` and the weighted density in direction `s`. -/
noncomputable def fluxVariation (p w r s : Ω → ℝ) (x : Ω) : ℝ :=
  ((∫ y, p y ∂μ) / ∫ y, w y ∂μ) * s x -
    flux μ p w x * ((∫ y, s y ∂μ) / (∫ y, w y ∂μ) - (∫ y, r y ∂μ) / ∫ y, p y ∂μ)

/-- The directional derivative at zero is the exact quotient derivative of the flux.
Taking `w = v * p` and `s = v * r` gives the density term in V13, equation (2). -/
theorem hasDerivAt_flux (p w r s : Ω → ℝ) (x : Ω)
    (hp : Integrable p μ) (hw : Integrable w μ) (hr : Integrable r μ) (hs : Integrable s μ)
    (hq : (∫ y, p y ∂μ) ≠ 0) (hA : (∫ y, w y ∂μ) ≠ 0) :
    HasDerivAt (fun z : ℝ => flux μ (fun y => p y + z * r y) (fun y => w y + z * s y) x)
      (fluxVariation μ p w r s x) 0 := by
  have hintegral (g h : Ω → ℝ) (hg : Integrable g μ) (hh : Integrable h μ) (z : ℝ) :
      (∫ y, g y + z * h y ∂μ) = (∫ y, g y ∂μ) + z * ∫ y, h y ∂μ := by
    rw [integral_add hg (hh.const_mul z), integral_const_mul]
  have hmass : HasDerivAt (fun z : ℝ => (∫ y, p y ∂μ) + z * (∫ y, r y ∂μ)) (∫ y, r y ∂μ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (∫ y, r y ∂μ)).const_add (∫ y, p y ∂μ)
  have hmoment : HasDerivAt (fun z : ℝ => (∫ y, w y ∂μ) + z * (∫ y, s y ∂μ)) (∫ y, s y ∂μ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (∫ y, s y ∂μ)).const_add (∫ y, w y ∂μ)
  have hpoint : HasDerivAt (fun z : ℝ => w x + z * s x) (s x) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (s x)).const_add (w x)
  have hnonzero : (∫ y, w y ∂μ) + 0 * (∫ y, s y ∂μ) ≠ 0 := by simpa using hA
  have h := (hmass.div hmoment hnonzero).mul hpoint
  convert h using 1
  · ext z
    simp only [flux, hintegral p r hp hr, hintegral w s hw hs, Pi.div_apply, Pi.mul_apply]
  · simp only [fluxVariation, flux, Pi.div_apply, zero_mul, add_zero]
    field_simp [hq, hA]
    ring

/-- The derivative preserves the marginal at first order, with the density mass derivative as its integral. -/
theorem integral_fluxVariation (p w r s : Ω → ℝ) (hw : Integrable w μ) (hs : Integrable s μ)
    (hq : (∫ y, p y ∂μ) ≠ 0) (hA : (∫ y, w y ∂μ) ≠ 0) :
    ∫ x, fluxVariation μ p w r s x ∂μ = ∫ x, r x ∂μ := by
  unfold fluxVariation
  have hf : Integrable (flux μ p w) μ := hw.const_mul _
  rw [integral_sub (hs.const_mul _) (hf.mul_const _), integral_const_mul, integral_mul_const, integral_flux μ p w hA]
  field_simp [hq, hA]
  ring

/-- The density term of V13, equation (2), written with the local variance-to-moment ratio. -/
theorem densityVariation_eq (p v r : Ω → ℝ) (x : Ω)
    (hq : (∫ y, p y ∂μ) ≠ 0) (hA : (∫ y, v y * p y ∂μ) ≠ 0) :
    fluxVariation μ p (v * p) r (v * r) x =
      (v x / ((∫ y, v y * p y ∂μ) / ∫ y, p y ∂μ)) * r x -
        flux μ p (v * p) x * ((∫ y, v y * r y ∂μ) / (∫ y, v y * p y ∂μ) -
          (∫ y, r y ∂μ) / ∫ y, p y ∂μ) := by
  simp only [fluxVariation, Pi.mul_apply]
  congr 1
  field_simp [hq, hA]

/-- The centered density-moment derivative in (2) also has its combined integral form. -/
theorem densityMomentVariation_eq (p v r : Ω → ℝ) (hr : Integrable r μ)
    (hvr : Integrable (v * r) μ) (hq : (∫ y, p y ∂μ) ≠ 0) (hA : (∫ y, v y * p y ∂μ) ≠ 0) :
    (∫ y, v y * r y ∂μ) / (∫ y, v y * p y ∂μ) - (∫ y, r y ∂μ) / (∫ y, p y ∂μ) =
      (∫ y, (v y / ((∫ z, v z * p z ∂μ) / ∫ z, p z ∂μ) - 1) * r y ∂μ) / ∫ y, p y ∂μ := by
  let q := ∫ y, p y ∂μ
  let A := ∫ y, v y * p y ∂μ
  have he (y : Ω) : (v y / (A / q) - 1) * r y = (q / A) * (v y * r y) - r y := by
    field_simp [show q ≠ 0 from hq, show A ≠ 0 from hA]
  change (∫ y, v y * r y ∂μ) / A - (∫ y, r y ∂μ) / q =
    (∫ y, (v y / (A / q) - 1) * r y ∂μ) / q
  simp_rw [he]
  have hvr' : Integrable (fun y => v y * r y) μ := hvr
  rw [integral_sub (hvr'.const_mul (q / A)) hr, integral_const_mul]
  field_simp [show q ≠ 0 from hq, show A ≠ 0 from hA]

/-- The variance direction is centered under the variance-tilted factor law.
Only the support of the reference density matters for dividing by the variance. -/
theorem varianceVariation_eq (p v j : Ω → ℝ) (x : Ω)
    (hv : ∀ᵐ y ∂μ, v y ≠ 0 ∨ p y = 0) (hx : v x ≠ 0 ∨ p x = 0) :
    fluxVariation μ p (v * p) 0 (j * p) x =
      flux μ p (v * p) x * (j x / v x - mean μ (v * p) (fun y => j y / v y)) := by
  have he (y : Ω) (hy : v y ≠ 0 ∨ p y = 0) : v y * p y * (j y / v y) = j y * p y := by
    rcases hy with hy | hy
    · field_simp [hy]
    · simp [hy]
  have heint : (∫ y, (v * p) y * (j y / v y) ∂μ) = ∫ y, (j * p) y ∂μ :=
    integral_congr_ae (hv.mono he)
  simp only [fluxVariation, integral_zero, Pi.zero_apply, zero_div, sub_zero, mean, heint]
  rw [mul_sub]
  congr 1
  change ((∫ y, p y ∂μ) / ∫ y, (v * p) y ∂μ) * (j x * p x) =
    (((∫ y, p y ∂μ) / ∫ y, (v * p) y ∂μ) * (v x * p x)) * (j x / v x)
  rw [mul_assoc, he x hx]

end DufetelleMath.MathematicalFinance.RelativeFlux
