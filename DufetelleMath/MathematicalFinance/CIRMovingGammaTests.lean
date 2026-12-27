/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import DufetelleMath.MathematicalFinance.TiltedGammaMoments
import Foundations.Analysis.MovingMassGalerkin
import Foundations.Probability.GammaPowerMoments
import Mathlib.MeasureTheory.Integral.Prod

/-! Centered tensor tests and their mass matrices in CIR gamma pivots. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The unnormalized tilted gamma measure is a scaled gamma measure at
the lowered rate. The density identity holds also off the positive ray. -/
theorem gammaMeasure_withDensity_expTilt {ν rate tilt : ℝ}
    (hr : 0 < rate) (ht : tilt < rate) :
    (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (Real.exp (tilt * y))) =
      ENNReal.ofReal ((rate / (rate - tilt)) ^ ν) • gammaMeasure ν (rate - tilt) := by
  have hR := sub_pos.mpr ht
  have hMeas : Measurable (fun y => ENNReal.ofReal (Real.exp (tilt * y))) := by fun_prop
  have hPDF (r : ℝ) : Measurable (gammaPDF ν r) :=
    (measurable_gammaPDFReal ν r).ennreal_ofReal
  rw [gammaMeasure, ← withDensity_mul volume (hPDF rate) hMeas,
    gammaMeasure, ← withDensity_smul _ (hPDF (rate - tilt))]
  refine withDensity_congr_ae (Eventually.of_forall (fun y => ?_))
  by_cases hy : 0 ≤ y
  · change ENNReal.ofReal (gammaPDFReal ν rate y) * ENNReal.ofReal (Real.exp (tilt * y)) =
      ENNReal.ofReal ((rate / (rate - tilt)) ^ ν) * ENNReal.ofReal (gammaPDFReal ν (rate - tilt) y)
    rw [mul_comm _ (ENNReal.ofReal (Real.exp _)), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), gammaPDFReal_expTilt_eq hr hR hy]
  · have hy' := lt_of_not_ge hy
    change gammaPDF ν rate y * _ = _ * gammaPDF ν (rate - tilt) y
    rw [gammaPDF_of_neg hy', gammaPDF_of_neg hy', zero_mul, mul_zero]

/-- Every nonnegative integer moment has an integrable exponential envelope
at tilts strictly below the rate of the reference factor. -/
theorem integrable_gammaMeasure_expTilt_pow {ν rate tilt : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (ht : tilt < rate) (n : ℕ) :
    Integrable (fun y => Real.exp (tilt * y) * y ^ n) (gammaMeasure ν rate) := by
  have hg := DufetelleMath.Probability.integrable_gammaMeasure_rpow
    (a := ν) (r := rate - tilt) (t := (n : ℝ)) hν (sub_pos.mpr ht) (by positivity)
  have h₀ : Integrable (fun y : ℝ => y ^ n) (gammaMeasure ν (rate - tilt)) := by
    simpa only [Real.rpow_natCast] using hg
  have hexp : Measurable (fun y => ENNReal.ofReal (Real.exp (tilt * y))) := by fun_prop
  have h₁ : Integrable (fun y : ℝ => y ^ n)
      ((gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (Real.exp (tilt * y)))) := by
    rw [gammaMeasure_withDensity_expTilt (ν := ν) hr ht]
    exact h₀.smul_measure ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' hexp
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp h₁

/-- The reference gamma factor is nonnegative almost surely. -/
theorem ae_nonneg_gammaMeasure (ν rate : ℝ) : ∀ᵐ y ∂gammaMeasure ν rate, 0 ≤ y := by
  rw [ae_iff]
  change gammaMeasure ν rate {y | ¬ 0 ≤ y} = 0
  rw [show {y : ℝ | ¬ 0 ≤ y} = Iio 0 by ext; simp]
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun measurableSet_Iio (fun y hy => gammaPDF_of_neg hy), lintegral_zero]

/-- A product of an integrable price profile and a bounded factor profile
has tilted gamma envelopes at every nonnegative integer moment order. -/
theorem integrable_gammaTilt_product_of_bounded
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {ν rate tilt : ℝ} (hν : 0 < ν) (hr : 0 < rate) (ht : tilt < rate)
    {price : X → ℝ} (hprice : Integrable price μ) {fiber : ℝ → ℝ} (hfiber : Measurable fiber)
    {B : ℝ} (hB : ∀ y, ‖fiber y‖ ≤ B) (n : ℕ) :
    Integrable (fun z : X × ℝ => Real.exp (tilt * z.2) * (z.2 ^ n * (price z.1 * fiber z.2)))
      (μ.prod (gammaMeasure ν rate)) := by
  let : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν hr
  have hg : Integrable (fun y : ℝ => Real.exp (tilt * y) * y ^ n * fiber y) (gammaMeasure ν rate) := by
    have h₀ := integrable_gammaMeasure_expTilt_pow hν hr ht n
    refine (h₀.norm.mul_const B).mono' ?_ ?_
    · exact ((by fun_prop : Measurable (fun y : ℝ => Real.exp (tilt * y) * y ^ n)).mul
        hfiber).aestronglyMeasurable
    · exact Eventually.of_forall (fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _))
  convert hprice.mul_prod hg using 1
  funext z
  ring

/-- A separable test is centered under the original gamma measure. -/
noncomputable def cirCenteredTensorTest {X : Type*} (ν rate : ℝ)
    (price : X → ℝ) (fiber : ℝ → ℝ) (z : X × ℝ) : ℝ :=
  price z.1 * (fiber z.2 - ∫ y, fiber y ∂gammaMeasure ν rate)

/-- The original gamma mean of a tensor test vanishes for every price coordinate. -/
theorem integral_cirCenteredTensorTest {X : Type*} {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (price : X → ℝ) (fiber : ℝ → ℝ)
    (hfiber : Integrable fiber (gammaMeasure ν rate)) (x : X) :
    (∫ y, cirCenteredTensorTest ν rate price fiber (x, y) ∂gammaMeasure ν rate) = 0 := by
  let : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν hr
  simp only [cirCenteredTensorTest, MeasureTheory.integral_const_mul]
  rw [integral_sub hfiber (integrable_const _), integral_const]
  simp

/-- Each pair of centered tensor tests has every tilted gamma moment needed
for the mass matrix and the derivative of the moving pivot. -/
theorem integrable_cirCenteredTensor_pair {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {ν rate upper : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (hu : upper < rate)
    (p q : X → ℝ) (f g : ℝ → ℝ) (hpq : Integrable (fun x => p x * q x) μ)
    (hf : Measurable f) (hg : Measurable g) {F G : ℝ}
    (hF : ∀ y, ‖f y‖ ≤ F) (hG : ∀ y, ‖g y‖ ≤ G) (n : ℕ) :
    Integrable (fun z : X × ℝ => Real.exp (upper * z.2) *
      (z.2 ^ n * (cirCenteredTensorTest ν rate p f z * cirCenteredTensorTest ν rate q g z)))
      (μ.prod (gammaMeasure ν rate)) := by
  let f₀ := ∫ y, f y ∂gammaMeasure ν rate
  let g₀ := ∫ y, g y ∂gammaMeasure ν rate
  have hmeas : Measurable (fun y => (f y - f₀) * (g y - g₀)) :=
    (hf.sub_const _).mul (hg.sub_const _)
  have hbound (y : ℝ) : ‖(f y - f₀) * (g y - g₀)‖ ≤ (F + ‖f₀‖) * (G + ‖g₀‖) := by
    rw [norm_mul]
    have boundF : ‖f y - f₀‖ ≤ F + ‖f₀‖ :=
      (norm_sub_le _ _).trans (add_le_add (hF y) le_rfl)
    have boundG : ‖g y - g₀‖ ≤ G + ‖g₀‖ :=
      (norm_sub_le _ _).trans (add_le_add (hG y) le_rfl)
    exact mul_le_mul boundF boundG (norm_nonneg _) ((norm_nonneg _).trans boundF)
  have h := integrable_gammaTilt_product_of_bounded μ hν hr hu hpq hmeas hbound n
  convert h using 1
  funext z
  dsimp only [cirCenteredTensorTest, f₀, g₀]
  ring

/-- The mass matrix of the manuscript's centered tensor tests is positive
and continuous on the short time interval. Its tilted moment envelopes come
from the reference gamma law. -/
theorem exists_cirCenteredTensor_mass
    {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {ν rate a L T upper : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hu : upper < rate)
    (htilt : ∀ t ∈ Icc 0 T, a - L * t < upper)
    (price : ι → X → ℝ) (fiber : ι → ℝ → ℝ)
    (hprice : ∀ i, Measurable (price i)) (hfiber : ∀ i, Measurable (fiber i))
    (hp : ∀ i j, Integrable (fun x => price i x * price j x) μ)
    (bound : ι → ℝ) (hbound : ∀ i y, ‖fiber i y‖ ≤ bound i)
    (hindependent : ∀ x : ι → ℝ, (fun z => ∑ i, x i * cirCenteredTensorTest ν rate (price i) (fiber i) z)
      =ᵐ[μ.prod (gammaMeasure ν rate)] 0 → x = 0) :
    ∃ mass : C(Icc (0 : ℝ) T, Matrix ι ι ℝ), ∀ t,
      mass t = Analysis.expTiltMass (μ.prod (gammaMeasure ν rate)) Prod.snd
        (fun i => cirCenteredTensorTest ν rate (price i) (fiber i)) a L t.1 ∧ (mass t).PosDef := by
  let : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν hr
  have hpos : ∀ᵐ z : X × ℝ ∂μ.prod (gammaMeasure ν rate), 0 ≤ z.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_snd)]
    exact Eventually.of_forall (fun _ => ae_nonneg_gammaMeasure ν rate)
  have hmeas (i : ι) : Measurable (cirCenteredTensorTest ν rate (price i) (fiber i)) :=
    ((hprice i).comp measurable_fst).mul (((hfiber i).sub_const _).comp measurable_snd)
  refine Analysis.exists_expTiltMass_continuousMap _ Prod.snd _ measurable_snd.aestronglyMeasurable
    (fun i => (hmeas i).aestronglyMeasurable) hpos htilt (fun i j => ?_) (fun i j => ?_) hindependent
  · simpa only [pow_zero, one_mul] using integrable_cirCenteredTensor_pair μ hν hr hu
      (price i) (price j) (fiber i) (fiber j) (hp i j) (hfiber i) (hfiber j) (hbound i) (hbound j) 0
  · simpa only [pow_one] using integrable_cirCenteredTensor_pair μ hν hr hu
      (price i) (price j) (fiber i) (fiber j) (hp i j) (hfiber i) (hfiber j) (hbound i) (hbound j) 1

/-- The raw tilted gamma moment is its gamma moment at the lowered
rate, multiplied by the normalization of the exponential tilt. -/
theorem integral_gammaMeasure_expTilt_pow {ν rate tilt : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (ht : tilt < rate) (n : ℕ) :
    (∫ y, Real.exp (tilt*y)*y^n ∂gammaMeasure ν rate) =
      (rate/(rate-tilt))^ν * (Real.Gamma (ν+n)/(Real.Gamma ν*(rate-tilt)^n)) := by
  have hMeas : Measurable (fun y => ENNReal.ofReal (Real.exp (tilt*y))) := by fun_prop
  have hEq := integral_withDensity_eq_integral_toReal_smul (μ := gammaMeasure ν rate) hMeas
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) (fun y : ℝ => y^n)
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] at hEq
  rw [← hEq, gammaMeasure_withDensity_expTilt hr ht, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  congr 1
  simpa only [Real.rpow_natCast] using DufetelleMath.Probability.integral_gammaMeasure_rpow
    (a := ν) (r := rate-tilt) (t := (n : ℝ)) hν (sub_pos.mpr ht) (by positivity)

/-- A polynomial envelope on a CIR source yields a squared moving-pivot
budget proportional to the duration. The spatial and gamma moments are
separated, with the latter computed at the largest permitted tilt. -/
theorem integral_gammaTilt_shortSource_sq_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {ν rate upper T C : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hu : upper < rate)
    (hT : 0 ≤ T) (n : ℕ)
    (tilt : ℝ → ℝ) (profile : X → ℝ) (source : ℝ × (X × ℝ) → ℝ)
    (hTiltMeas : Measurable tilt) (hSourceMeas : Measurable source)
    (hTilt : ∀ t ∈ Ioc 0 T, tilt t ≤ upper)
    (hProfile : Integrable (fun x => (profile x)^2) μ)
    (hSource : ∀ t ∈ Ioc 0 T, ∀ x y, 0 < y →
      |source (t,x,y)| ≤ C * |profile x| * y^n) :
    let joint := (volume.restrict (Ioc 0 T)).prod (μ.prod (gammaMeasure ν rate))
    Integrable (fun z => Real.exp (tilt z.1*z.2.2)*(source z)^2) joint ∧
    (∫ z, Real.exp (tilt z.1*z.2.2)*(source z)^2 ∂joint) ≤
      T*C^2 * (∫ x, (profile x)^2 ∂μ) *
        ((rate/(rate-upper))^ν * (Real.Gamma (ν+2*n)/(Real.Gamma ν*(rate-upper)^(2*n)))) := by
  intro joint
  let γ := gammaMeasure ν rate
  let time := volume.restrict (Ioc 0 T)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  let : NullSingletonClass γ := by dsimp only [γ, gammaMeasure]; infer_instance
  have hypos : ∀ᵐ y ∂γ, 0 < y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, γ.ae_ne (0 : ℝ)] with y hy hne
    exact lt_of_le_of_ne hy hne.symm
  have hyProd : ∀ᵐ z : X × ℝ ∂μ.prod γ, 0 < z.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
    exact Eventually.of_forall (fun _ => hypos)
  have hjoint : ∀ᵐ z : ℝ × (X × ℝ) ∂joint, z.1 ∈ Ioc 0 T ∧ 0 < z.2.2 := by
    change ∀ᵐ z : ℝ × (X × ℝ) ∂time.prod (μ.prod γ), _
    have hm : MeasurableSet {z : ℝ × (X × ℝ) | z.1 ∈ Ioc 0 T ∧ 0 < z.2.2} :=
      (measurable_fst measurableSet_Ioc).inter
        (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hyProd.mono (fun _ hy => ⟨ht,hy⟩)
  let moment (y : ℝ) := Real.exp (upper*y)*y^(2*n)
  have hMoment : Integrable moment γ := integrable_gammaMeasure_expTilt_pow hν hr hu (2*n)
  have hBound : Integrable (fun z : ℝ × (X × ℝ) => C^2*((profile z.2.1)^2*moment z.2.2)) joint :=
    (integrable_const (μ := time) (C^2)).mul_prod (hProfile.mul_prod hMoment)
  let energy (z : ℝ × (X × ℝ)) := Real.exp (tilt z.1*z.2.2)*(source z)^2
  have hEnergy₀ (z : ℝ × (X × ℝ)) : 0 ≤ energy z :=
    mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hdom : ∀ᵐ z ∂joint, energy z ≤ C^2*((profile z.2.1)^2*moment z.2.2) := by
    filter_upwards [hjoint] with z hz
    have hs := hSource z.1 hz.1 z.2.1 z.2.2 hz.2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs, mul_pow, mul_pow, sq_abs, ← pow_mul] at hsq
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hTilt z.1 hz.1) hz.2.le)
    change _ ≤ C^2*((profile z.2.1)^2*(Real.exp (upper*z.2.2)*z.2.2^(2*n)))
    exact (mul_le_mul hexp hsq (sq_nonneg _) (Real.exp_nonneg _)).trans_eq
      (by rw [Nat.mul_comm n 2]; ring)
  have iEnergy : Integrable energy joint :=
    hBound.mono' (by fun_prop) (hdom.mono (fun z hz => by rwa [Real.norm_eq_abs, abs_of_nonneg (hEnergy₀ z)]))
  refine ⟨iEnergy, ?_⟩
  have h := integral_mono_ae iEnergy hBound hdom
  have hProd :
      (∫ z : ℝ × (X × ℝ), C^2*((profile z.2.1)^2*moment z.2.2) ∂joint) =
        (∫ _ : ℝ, C^2 ∂time) * (∫ x, (profile x)^2 ∂μ) * ∫ y, moment y ∂γ := by
    change (∫ z : ℝ × (X × ℝ), C^2*((profile z.2.1)^2*moment z.2.2) ∂time.prod (μ.prod γ)) = _
    rw [integral_prod_mul (fun _ : ℝ => C^2) (fun z : X × ℝ => (profile z.1)^2 * moment z.2),
      integral_prod_mul (fun x => (profile x)^2) moment, mul_assoc]
  have hTime : (∫ _ : ℝ, C^2 ∂time) = T*C^2 := by
    rw [integral_const, smul_eq_mul, measureReal_def]
    have hLength : time univ = ENNReal.ofReal T := by
      simp [time, Measure.restrict_apply, Real.volume_Ioc]
    rw [hLength, ENNReal.toReal_ofReal hT]
  have hValue : (∫ y, moment y ∂γ) =
      (rate/(rate-upper))^ν * (Real.Gamma (ν+2*n)/(Real.Gamma ν*(rate-upper)^(2*n))) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using integral_gammaMeasure_expTilt_pow hν hr hu (2*n)
  rwa [hProd, hTime, hValue] at h

end DufetelleMath.MathematicalFinance
