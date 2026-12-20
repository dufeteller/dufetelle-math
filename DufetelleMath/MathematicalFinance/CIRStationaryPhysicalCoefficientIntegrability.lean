import DufetelleMath.MathematicalFinance.CIRStationaryPhysicalDensityCalibration
import DufetelleMath.MathematicalFinance.CIRPhysicalDensityFactorMoments

/-! Integrability of the physical drift and covariance on the stationary relative law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

/-- The measured physical law has integrable factor powers from the
central light square norm of the relative state. -/
theorem integrable_cirStationaryRelativeDensity_factor_pow {b ν rate : ℝ}
    (hb : 1 ≤ b) (hν : 0 < ν) (hr : 0 < rate) (u : ℝ × ℝ → ℝ) (hu : Measurable u)
    (hu₂ : MemLp u 2 (cirEnergyMeasure ν rate 0 false))
    (hpos : ∀ᵐ z ∂cirEnergyMeasure ν rate 0 false, 0 ≤ 1+u z) (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => z.2^n)
      ((cirStationaryInitialTraceLaw b ν rate).withDensity (fun z => ENNReal.ofReal (1+u z))) := by
  let Q := cirStationaryInitialPriceLaw b
  let : IsProbabilityMeasure Q := isProbabilityMeasure_cirStationaryInitialPriceLaw hb
  have hDom := cirStationaryInitialTraceLaw_le_smul_lightEnergy hb hν hr
  exact integrable_cirRelativeDensity_factor_pow hν hr Q u hu
    ((hu₂.smul_measure ENNReal.ofReal_ne_top).mono_measure hDom)
    ((Measure.absolutelyContinuous_of_le_smul hDom).ae_le hpos) n

/-- The calibrated variance and a linear factor budget control all drift
and covariance entries of the physical two-coordinate equation. -/
theorem cirStationaryRelativeDensity_physical_coefficients_integrable {b ν rate : ℝ}
    (hb : 1 ≤ b) (hν : 0 < ν) (hr : 0 < rate) (u : ℝ × ℝ → ℝ) (hu : Measurable u)
    (hu₂ : MemLp u 2 (cirEnergyMeasure ν rate 0 false))
    (hpos : ∀ᵐ z ∂cirEnergyMeasure ν rate 0 false, 0 ≤ 1+u z)
    (v drift η corr : ℝ × ℝ → ℝ) (hV : Measurable v) (hDrift : Measurable drift)
    (hη : Measurable η) (hCorr : Measurable corr) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    let μ := (cirStationaryInitialTraceLaw b ν rate).withDensity (fun z => ENNReal.ofReal (1+u z))
    Integrable v μ → (∀ᵐ z ∂μ, 0 ≤ v z ∧ |corr z| ≤ 1 ∧ |drift z| ≤ B*(1+|z.2|) ∧ (η z)^2 ≤ D*|z.2|) →
    Integrable (fun z => -v z/2) μ ∧ Integrable drift μ ∧ Integrable (fun z => (η z)^2) μ ∧
      Integrable (fun z => corr z*Real.sqrt (v z)*η z) μ := by
  intro μ hv hLocal
  have hMass := integrable_cirStationaryRelativeDensity_factor_pow hb hν hr u hu hu₂ hpos 0
  have hY := integrable_cirStationaryRelativeDensity_factor_pow hb hν hr u hu hu₂ hpos 1
  have hOne : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) μ := by simpa only [pow_zero] using hMass
  have hAbs : Integrable (fun z : ℝ × ℝ => |z.2|) μ := by simpa only [pow_one] using hY.abs
  have hD₁ : Integrable drift μ := ((hOne.add hAbs).const_mul B).mono' hDrift.aestronglyMeasurable
    (hLocal.mono fun _ hz => by simpa only [Real.norm_eq_abs,Pi.add_apply] using hz.2.2.1)
  have hD₂ : Integrable (fun z => (η z)^2) μ := (hAbs.const_mul D).mono' (hη.pow_const 2).aestronglyMeasurable
    (hLocal.mono fun z hz => by simpa only [Real.norm_of_nonneg (sq_nonneg (η z))] using hz.2.2.2)
  refine ⟨hv.neg.div_const 2,hD₁,hD₂,?_⟩
  refine ((hv.add hD₂).div_const 2).mono'
    ((hCorr.mul (Real.continuous_sqrt.measurable.comp hV)).mul hη).aestronglyMeasurable ?_
  filter_upwards [hLocal] with z hz
  have hS : 0 ≤ Real.sqrt (v z) := Real.sqrt_nonneg _
  have hs : (Real.sqrt (v z))^2 = v z := Real.sq_sqrt hz.1
  calc
    ‖corr z*Real.sqrt (v z)*η z‖ = |corr z| *(Real.sqrt (v z)*|η z|) := by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hS,mul_assoc]
    _ ≤ 1*(Real.sqrt (v z)*|η z|) := mul_le_mul_of_nonneg_right hz.2.1 (mul_nonneg hS (abs_nonneg _))
    _ ≤ _ := by
      change 1*(Real.sqrt (v z)*|η z|) ≤ (v z+(η z)^2)/2
      nlinarith only [sq_nonneg (Real.sqrt (v z)-|η z|),sq_abs (η z),hs]

end DufetelleMath.MathematicalFinance
