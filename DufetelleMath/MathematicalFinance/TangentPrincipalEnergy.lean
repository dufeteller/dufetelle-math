/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.CenteredRawFisherCoercivity
import LSV.Entropy
import Foundations.Analysis.PeriodicFibreKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The centred principal energy and the periodic mixed term of the nonlocal tangent. -/

open MeasureTheory Set

namespace DufetelleMath.MathematicalFinance

section Fibre

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The subtracted mean is taken against the variance-tilted probability. -/
noncomputable def tangentTiltedMean (m z : Ω → ℝ) : ℝ := ∫ y, m y * z y ∂μ

/-- The mixed coefficient in the principal part of the linearized flux. -/
noncomputable def tangentMixedCoefficient (a : ℝ) (m η ρ : Ω → ℝ) (y : Ω) : ℝ :=
  ρ y * Real.sqrt (a * m y) * η y

/-- The price direction is centred only in the first component of the principal flux. -/
noncomputable def tangentPrincipalDensity (a : ℝ) (m η ρ z w : Ω → ℝ) (D : ℝ) (y : Ω) : ℝ :=
  a / 2 * (m y * (z y - D) * z y) + tangentMixedCoefficient a m η ρ y * z y * w y +
    (η y * w y)^2 / 2

/-- The correlated square with the centred price direction in both components. -/
noncomputable def centredTangentDensity (a : ℝ) (m η ρ z w : Ω → ℝ) (D : ℝ) (y : Ω) : ℝ :=
  a / 2 * (m y * (z y - D)^2) + tangentMixedCoefficient a m η ρ y * (z y - D) * w y +
    (η y * w y)^2 / 2

/-- Centring the principal energy leaves only the mixed correction. The diagonal
linear term integrates to zero against the normalized tilt. -/
theorem integral_tangentPrincipalDensity_eq (a : ℝ) (m η ρ z w : Ω → ℝ)
    (hm : Integrable m μ) (hmz : Integrable (fun y => m y * z y) μ)
    (hm₁ : ∫ y, m y ∂μ = 1)
    (hcentral : Integrable (centredTangentDensity a m η ρ z w (tangentTiltedMean μ m z)) μ)
    (hmixed : Integrable (fun y => tangentMixedCoefficient a m η ρ y * w y) μ) :
    (∫ y, tangentPrincipalDensity a m η ρ z w (tangentTiltedMean μ m z) y ∂μ) =
      (∫ y, centredTangentDensity a m η ρ z w (tangentTiltedMean μ m z) y ∂μ) +
        tangentTiltedMean μ m z * ∫ y, tangentMixedCoefficient a m η ρ y * w y ∂μ := by
  let D := tangentTiltedMean μ m z
  have he (y : Ω) : tangentPrincipalDensity a m η ρ z w D y =
      centredTangentDensity a m η ρ z w D y +
        (a * D / 2) * (m y * (z y - D)) + D * (tangentMixedCoefficient a m η ρ y * w y) := by
    simp only [tangentPrincipalDensity, centredTangentDensity]
    ring
  have hdiff : Integrable (fun y => m y * (z y - D)) μ := by
    simpa only [mul_sub] using hmz.sub' (hm.mul_const D)
  have hz0 : (∫ y, m y * (z y - D) ∂μ) = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub hmz (hm.mul_const D), integral_mul_const, hm₁, one_mul]
    exact sub_self _
  change (∫ y, tangentPrincipalDensity a m η ρ z w D y ∂μ) =
    (∫ y, centredTangentDensity a m η ρ z w D y ∂μ) + D * ∫ y, tangentMixedCoefficient a m η ρ y * w y ∂μ
  simp_rw [he]
  rw [integral_add (hcentral.fun_add (hdiff.const_mul (a * D / 2))) (hmixed.const_mul D),
    integral_add hcentral (hdiff.const_mul (a * D / 2)), integral_const_mul,
    integral_const_mul, hz0, mul_zero, add_zero]

/-- Correlations of absolute value at most `ρmax` bound the centred form from below
on every fibre, with the factor `1 - ρmax` and no further smallness condition. -/
theorem tangentPrincipalDensity_coercive (a ρmax : ℝ) (m η ρ z w : Ω → ℝ)
    (ha : 0 ≤ a) (hm₀ : ∀ᵐ y ∂μ, 0 ≤ m y) (hρ : ∀ᵐ y ∂μ, |ρ y| ≤ ρmax)
    (hm : Integrable m μ) (hmz : Integrable (fun y => m y * z y) μ) (hm₁ : ∫ y, m y ∂μ = 1)
    (hx : Integrable (fun y => m y * (z y - tangentTiltedMean μ m z)^2) μ)
    (hy : Integrable (fun y => (η y * w y)^2) μ)
    (hcentral : Integrable (centredTangentDensity a m η ρ z w (tangentTiltedMean μ m z)) μ)
    (hmixed : Integrable (fun y => tangentMixedCoefficient a m η ρ y * w y) μ) :
    let D := tangentTiltedMean μ m z
    (1 - ρmax) / 2 * (a * (∫ y, m y * (z y - D)^2 ∂μ) + ∫ y, (η y * w y)^2 ∂μ) +
      D * (∫ y, tangentMixedCoefficient a m η ρ y * w y ∂μ) ≤
      ∫ y, tangentPrincipalDensity a m η ρ z w D y ∂μ := by
  intro D
  have hpoint : ∀ᵐ y ∂μ, (1 - ρmax) / 2 * (a * (m y * (z y - D)^2) + (η y * w y)^2) ≤
      centredTangentDensity a m η ρ z w D y := by
    filter_upwards [hm₀, hρ] with y hmy hρy
    have h := LSV.correlation_coercivity_uniform (ρ y) ρmax
      (Real.sqrt (a * m y) * (z y - D)) (η y * w y) hρy
    rw [mul_pow (Real.sqrt _) (z y - D), Real.sq_sqrt (mul_nonneg ha hmy)] at h
    unfold centredTangentDensity tangentMixedCoefficient
    nlinarith only [h]
  have hi := integral_mono_ae (((hx.const_mul a).add hy).const_mul ((1 - ρmax) / 2)) hcentral hpoint
  change (∫ y, (1 - ρmax) / 2 * (a * (m y * (z y - D)^2) + (η y * w y)^2) ∂μ) ≤ _ at hi
  rw [integral_const_mul, integral_add (hx.const_mul a) hy, integral_const_mul] at hi
  rw [integral_tangentPrincipalDensity_eq μ a m η ρ z w hm hmz hm₁ hcentral hmixed]
  exact add_le_add_left hi _

variable [IsProbabilityMeasure μ]

/-- The horizontal centred energy controls the uncentred price gradient and the
removed conditional mean, with the exact two factors `J` and `J - 1`. -/
theorem tangent_horizontal_energy (m z : Ω → ℝ) (m₀ : ℝ)
    (hmpos : ∀ᵐ y ∂μ, 0 < m y) (hm₀ : ∀ᵐ y ∂μ, m₀ ≤ m y)
    (hm : Integrable m μ) (hi : Integrable (fun y => (m y)⁻¹) μ)
    (hz : Integrable z μ) (hmz : Integrable (fun y => m y * z y) μ)
    (hzsq : Integrable (fun y => (z y)^2) μ)
    (hm₁ : ∫ y, m y ∂μ = 1) (hz₀ : ∫ y, z y ∂μ = 0)
    (hcentre : Integrable (fun y => m y * (z y - tangentTiltedMean μ m z)^2) μ) :
    let D := tangentTiltedMean μ m z
    let J := ∫ y, (m y)⁻¹ ∂μ
    let V := ∫ y, m y * (z y - D)^2 ∂μ
    m₀ * (∫ y, (z y)^2 ∂μ) ≤ J * V ∧ D^2 ≤ (J - 1) * V := by
  intro D J V
  obtain ⟨hraw, hraw_le⟩ := LSV.centered_raw_fisher_bound m z hmpos hm hi hz hmz hm₁ hz₀ hcentre
  have hlow := integral_mono_ae (hzsq.const_mul m₀) hraw
    (hm₀.mono fun y hy => mul_le_mul_of_nonneg_right hy (sq_nonneg _))
  rw [integral_const_mul] at hlow
  exact ⟨hlow.trans hraw_le, LSV.centered_dissipation m z hmpos hm hi hz hmz hm₁ hz₀ hcentre⟩

end Fibre

/-- On one period, the mixed correction can be written using only the factor
derivative of the coefficient and the undifferentiated perturbation. -/
theorem tangent_mixed_periodic {C C' u u' : ℝ → ℝ} {period D : ℝ} (hL : 0 ≤ period)
    (hC : ∀ y ∈ Icc 0 period, HasDerivAt C (C' y) y)
    (hu : ∀ y ∈ Icc 0 period, HasDerivAt u (u' y) y)
    (hCi : IntervalIntegrable C' volume 0 period) (hui : IntervalIntegrable u' volume 0 period)
    (hCperiod : C period = C 0) (huperiod : u period = u 0) :
    D * (∫ y in 0..period, C y * u' y) = -D * (∫ y in 0..period, C' y * u y) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y hy => hC y (by simpa only [uIcc_of_le hL] using hy))
    (fun y hy => hu y (by simpa only [uIcc_of_le hL] using hy)) hCi hui
  rw [hCperiod, huperiod, sub_self, zero_sub] at h
  rw [h, mul_neg, neg_mul]

/-- Multiplication by the reference fibre density cancels its divisor in the
vertical score. The right-hand side is the Lebesgue integral used in integration
by parts on the period. -/
theorem integral_tangent_vertical_score {π C u' : ℝ → ℝ} (period : ℝ) (hL : 0 ≤ period)
    (hπ : AEMeasurable π (volume.restrict (Ioc 0 period)))
    (hπpos : ∀ᵐ y ∂volume.restrict (Ioc 0 period), 0 < π y) :
    (∫ y, C y * (u' y / π y) ∂(volume.restrict (Ioc 0 period)).withDensity
      (fun z => ENNReal.ofReal (π z))) = ∫ y in 0..period, C y * u' y := by
  rw [LSV.integral_withDensity_ofReal _ π hπ (hπpos.mono fun _ hy => hy.le), intervalIntegral.integral_of_le hL]
  apply integral_congr_ae
  filter_upwards [hπpos] with y hy
  field_simp [hy.ne']

/-- The unweighted square norm of the gradient is controlled by the weighted
square of its normalized score when the reference density has an upper bound. -/
theorem integral_tangent_gradient_sq_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (π z : Ω → ℝ) (P : ℝ) (hπ : AEMeasurable π ν)
    (hπpos : ∀ᵐ y ∂ν, 0 ≤ π y) (hπupper : ∀ᵐ y ∂ν, π y ≤ P)
    (hz : Integrable (fun y => π y * (z y)^2) ν)
    (hgrad : Integrable (fun y => (π y * z y)^2) ν) :
    (∫ y, (π y * z y)^2 ∂ν) ≤
      P * ∫ y, (z y)^2 ∂ν.withDensity (fun x => ENNReal.ofReal (π x)) := by
  rw [LSV.integral_withDensity_ofReal ν π hπ hπpos, ← integral_const_mul]
  apply integral_mono_ae hgrad (hz.const_mul P)
  filter_upwards [hπpos, hπupper] with y hn hu
  calc
    (π y * z y)^2 = (π y * π y) * (z y)^2 := by ring
    _ ≤ (P * π y) * (z y)^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu hn) (sq_nonneg _)
    _ = P * (π y * (z y)^2) := mul_assoc _ _ _

/-- The factor derivative of a bounded mixed coefficient costs only the
undifferentiated square norm on a unit-period fibre. -/
theorem sq_integral_tangent_mixed_derivative {C' u : ℝ → ℝ} {M : ℝ}
    (hC : Continuous C') (hu : Continuous u) (hM : ∀ y ∈ Icc (0 : ℝ) 1, |C' y| ≤ M) :
    (∫ y in (0 : ℝ)..1, C' y * u y)^2 ≤ M^2 * ∫ y in (0 : ℝ)..1, (u y)^2 := by
  simpa only [Analysis.fibreKernel, one_mul, one_pow] using
    Analysis.fibreKernel_sq_le (a := fun _ _ => 1) (b := fun _ => C') (u := fun _ => u)
      (x := 0) (y := 0) (A := 1) hC hu (by simp) hM

/-- The signed mixed correction is absorbed by one half of the horizontal
coercivity and a lower-order square. The factor energy keeps its full coefficient. -/
theorem tangent_absorb_mixed {α a V W D I B R E : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hV : 0 ≤ V) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hD : D^2 ≤ B * V) (hI : I^2 ≤ R)
    (hE : α / 2 * (a * V + W) - D * I ≤ E) :
    α * a / 4 * V + α / 2 * W ≤ E + B * R / (α * a) := by
  let c := α * a
  let s := Real.sqrt V
  let t := Real.sqrt (B * R)
  have hc : 0 < c := mul_pos hα ha
  have ht2 : t^2 = B * R := Real.sq_sqrt (mul_nonneg hB hR)
  have hs2 : s^2 = V := Real.sq_sqrt hV
  have hDI : (D * I)^2 ≤ B * V * R := by
    rw [mul_pow]
    exact mul_le_mul hD hI (sq_nonneg _) (mul_nonneg hB hV)
  have hDI' : D * I ≤ s * t := by
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ s * t by positivity)).mp
    rw [sq_abs, mul_pow s t, hs2, ht2]
    exact hDI.trans_eq (by ring)
  have hYoung : s * t ≤ c / 4 * V + (B * R) / c := by
    apply (mul_le_mul_iff_left₀ hc).mp
    rw [add_mul, div_mul_cancel₀ _ hc.ne']
    have hsquare := sq_nonneg (c * s - 2 * t)
    have he : c / 4 * V * c = (c * s)^2 / 4 := by rw [← hs2]; ring
    rw [he, ← ht2]
    nlinarith only [hsquare]
  change c / 4 * V + α / 2 * W ≤ E + B * R / c
  have hsplit : α / 2 * (a * V + W) = c / 2 * V + α / 2 * W := by dsimp [c]; ring
  rw [hsplit] at hE
  linarith only [hE, hDI', hYoung]

/-- The dissipative estimate for the actual principal flux on a price fibre of
the unit torus. The coefficient derivative is absorbed as a lower-order cost in
the perturbation itself. The probability is the prescribed reference fibre. -/
theorem tangent_periodic_principal_energy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (π m η ρ z w u C' u' : ℝ → ℝ) (a ρmax M : ℝ)
    (hμ : μ = (volume.restrict (Ioc 0 1)).withDensity (fun y => ENNReal.ofReal (π y)))
    (hπ : AEMeasurable π (volume.restrict (Ioc 0 1)))
    (hπpos : ∀ᵐ y ∂volume.restrict (Ioc 0 1), 0 < π y)
    (hw : ∀ y, w y = u' y / π y)
    (ha : 0 < a) (hρmax : ρmax < 1)
    (hρ : ∀ᵐ y ∂μ, |ρ y| ≤ ρmax) (hmpos : ∀ᵐ y ∂μ, 0 < m y)
    (hm : Integrable m μ) (hm₁ : ∫ y, m y ∂μ = 1)
    (hi : Integrable (fun y => (m y)⁻¹) μ)
    (hz : Integrable z μ) (hz₀ : ∫ y, z y ∂μ = 0)
    (hmz : Integrable (fun y => m y * z y) μ)
    (hx : Integrable (fun y => m y * (z y - tangentTiltedMean μ m z)^2) μ)
    (hy : Integrable (fun y => (η y * w y)^2) μ)
    (hcentral : Integrable (centredTangentDensity a m η ρ z w (tangentTiltedMean μ m z)) μ)
    (hmixed : Integrable (fun y => tangentMixedCoefficient a m η ρ y * w y) μ)
    (hC : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (tangentMixedCoefficient a m η ρ) (C' y) y)
    (hu : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' y) y)
    (hC' : Continuous C') (huc : Continuous u) (hui : IntervalIntegrable u' volume 0 1)
    (hCperiod : tangentMixedCoefficient a m η ρ 1 = tangentMixedCoefficient a m η ρ 0)
    (huperiod : u 1 = u 0) (hM : ∀ y ∈ Icc (0 : ℝ) 1, |C' y| ≤ M) :
    let D := tangentTiltedMean μ m z
    let V := ∫ y, m y * (z y - D)^2 ∂μ
    let W := ∫ y, (η y * w y)^2 ∂μ
    let J := ∫ y, (m y)⁻¹ ∂μ
    (1 - ρmax) * a / 4 * V + (1 - ρmax) / 2 * W ≤
      (∫ y, tangentPrincipalDensity a m η ρ z w D y ∂μ) +
        (J - 1) * (M^2 * ∫ y in (0 : ℝ)..1, (u y)^2) / ((1 - ρmax) * a) := by
  intro D V W J
  have hCscore : (∫ y, tangentMixedCoefficient a m η ρ y * w y ∂μ) =
      ∫ y in (0 : ℝ)..1, tangentMixedCoefficient a m η ρ y * u' y := by
    simp_rw [hw]
    rw [hμ]
    exact integral_tangent_vertical_score 1 zero_le_one hπ hπpos
  have hprincipal := tangentPrincipalDensity_coercive μ a ρmax m η ρ z w ha.le
    (hmpos.mono fun _ hy => hy.le) hρ hm hmz hm₁ hx hy hcentral hmixed
  dsimp only at hprincipal
  change (1 - ρmax) / 2 * (a * V + W) +
    D * (∫ y, tangentMixedCoefficient a m η ρ y * w y ∂μ) ≤ _ at hprincipal
  rw [hCscore, tangent_mixed_periodic zero_le_one hC hu (hC'.intervalIntegrable _ _) hui hCperiod huperiod,
    neg_mul, ← sub_eq_add_neg] at hprincipal
  have hV : 0 ≤ V := integral_nonneg_of_ae
    (hmpos.mono fun y hy => mul_nonneg hy.le (sq_nonneg (z y - D)))
  have hJ : 0 ≤ J - 1 := sub_nonneg.mpr (LSV.calibrated_inverse_weight_mean_ge_one m hmpos hm hi hm₁)
  have hD : D^2 ≤ (J - 1) * V := LSV.centered_dissipation m z hmpos hm hi hz hmz hm₁ hz₀ hx
  have hI := sq_integral_tangent_mixed_derivative hC' huc hM
  have hR : 0 ≤ M^2 * ∫ y in (0 : ℝ)..1, (u y)^2 :=
    mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)
  exact tangent_absorb_mixed (sub_pos.mpr hρmax) ha hV hJ hR hD hI hprincipal

end DufetelleMath.MathematicalFinance
