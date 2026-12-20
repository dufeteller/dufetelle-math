import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalCalibration
import DufetelleMath.MathematicalFinance.CIRPhysicalDensityFactorMoments

/-! Physical spot and factor moments of compensated relative states. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical joint law of a nonnegative centered light-energy state
preserves the spot expectation and admits every polynomial moment of the factor. -/
theorem cirCompensatedGaussianPhysicalDensity_moments {b ν rate : ℝ}
    (hb : 1 < b) (hν : 0 < ν) (hr : 0 < rate) (v : ℝ≥0)
    (u : ℝ × ℝ → ℝ) (hu : Measurable u) (hu₂ : MemLp u 2 (cirEnergyMeasure ν rate 0 false))
    (hpos : ∀ᵐ z ∂cirEnergyMeasure ν rate 0 false, 0 ≤ 1+u z)
    (hcenter : ∀ᵐ x ∂(volume : Measure ℝ), Integrable (fun y => u (x,y)) (gammaMeasure ν rate) ∧
      (∫ y, u (x,y) ∂gammaMeasure ν rate) = 0) :
    let μ := (cirGaussianCompensatedJointLaw b ν rate v).withDensity (fun z => ENNReal.ofReal (1+u z))
    (∀ n : ℕ, Integrable (fun z : ℝ × ℝ => z.2^n) μ) ∧
      Integrable (fun z : ℝ × ℝ => Real.exp z.1) μ ∧
      (∫ z, Real.exp z.1 ∂μ) = ∫ x, Real.exp x*cirStationaryPriceDensity b x := by
  intro μ
  let Q := cirGaussianCompensatedPriceLaw b v
  let γ := gammaMeasure ν rate
  let : IsProbabilityMeasure Q := isProbabilityMeasure_cirGaussianCompensatedPriceLaw hb.le v
  have hDom := cirGaussianCompensatedJointLaw_le_smul_lightEnergy hb.le hν hr (v := v) (V := v) le_rfl
  have hp : ∀ᵐ z ∂Q.prod γ, 0 ≤ 1+u z := (Measure.absolutelyContinuous_of_le_smul hDom).ae_le hpos
  have huQ : MemLp u 2 (Q.prod γ) := (hu₂.smul_measure ENNReal.ofReal_ne_top).mono_measure hDom
  have hac : Q ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _
  have hcenterQ := hac.ae_le hcenter
  have hm : μ.map Prod.fst = Q := (cirCenteredRelativeDensity_priceMarginal hν hr Q u hu hp hcenterQ).1
  have hF : AEMeasurable (Prod.fst : ℝ × ℝ → ℝ) μ := measurable_fst.aemeasurable
  obtain ⟨hI,hE⟩ := cirGaussianCompensatedPriceLaw_integrableSpot hb v
  have hInt : Integrable Real.exp (μ.map Prod.fst) := hm.symm ▸ hI
  have hTest : AEStronglyMeasurable Real.exp (μ.map Prod.fst) := Real.continuous_exp.aestronglyMeasurable
  refine ⟨(fun n => integrable_cirRelativeDensity_factor_pow hν hr Q u hu huQ hp n),
    (integrable_map_measure hTest hF).mp hInt,?_⟩
  exact (integral_map hF hTest).symm.trans ((congrArg (fun P => ∫ x, Real.exp x ∂P) hm).trans hE)

end DufetelleMath.MathematicalFinance
