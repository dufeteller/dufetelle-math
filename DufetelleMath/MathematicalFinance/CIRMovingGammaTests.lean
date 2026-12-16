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

end DufetelleMath.MathematicalFinance
