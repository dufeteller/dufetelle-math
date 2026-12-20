import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianProductDominance

/-! Physical conditional calibration with the compensated Gaussian marginal. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace DufetelleMath.MathematicalFinance

/-- A nonnegative centered compensated relative state with finite light energy has the prescribed
Gaussian price marginal and the physical calibrated conditional variance. -/
theorem cirGaussianCompensatedPhysicalDensity_calibrates {b ν rate : ℝ}
    (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (v : ℝ≥0)
    (u : ℝ × ℝ → ℝ) (hu : Measurable u) (hu₂ : MemLp u 2 (cirEnergyMeasure ν rate 0 false))
    (hpos : ∀ᵐ z ∂cirEnergyMeasure ν rate 0 false, 0 ≤ 1+u z)
    (hcenter : ∀ᵐ x ∂(volume : Measure ℝ), Integrable (fun y => u (x,y)) (gammaMeasure ν rate) ∧
      (∫ y, u (x,y) ∂gammaMeasure ν rate) = 0)
    (a : ℝ → ℝ) (ha : Measurable a) (haI : Integrable a (cirGaussianCompensatedPriceLaw b v)) :
    let γ := gammaMeasure ν rate
    let Q := cirGaussianCompensatedPriceLaw b v
    let ρ := (Q.prod γ).withDensity (fun z => ENNReal.ofReal (1+u z))
    let m (x : ℝ) := ∫ y, y*(1+u (x,y)) ∂γ
    let r (z : ℝ × ℝ) := a z.1/m z.1*z.2
    ρ.map Prod.fst = Q ∧ IsProbabilityMeasure ρ ∧ Integrable r ρ ∧
      (∫ z, |r z| ∂ρ) = ∫ x, |a x| ∂Q ∧
      ρ[r | MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] =ᵐ[ρ] fun z => a z.1 := by
  intro γ Q ρ m r
  let : IsProbabilityMeasure Q := isProbabilityMeasure_cirGaussianCompensatedPriceLaw hb v
  have hν₀ := zero_lt_one.trans hν
  have hab := cirGaussianCompensatedJointLaw_le_smul_lightEnergy hb hν₀ hr (v := v) (V := v) le_rfl
  have hAC := Measure.absolutelyContinuous_of_le_smul hab
  have hQ : Q ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _
  have hp : ∀ᵐ z ∂Q.prod γ, 0 ≤ 1+u z := hAC.ae_le hpos
  have huQ : MemLp u 2 (Q.prod γ) := (hu₂.smul_measure ENNReal.ofReal_ne_top).mono_measure hab
  have hC : ∀ᵐ x ∂Q, Integrable (fun y => u (x,y)) γ ∧ (∫ y, u (x,y) ∂γ) = 0 := hQ.ae_le hcenter
  have hMarg := cirCenteredRelativeDensity_priceMarginal hν₀ hr Q u hu hp hC
  have hCal := cirCenteredRelativeDensity_calibratedVariance_integrable hν hr Q u hu huQ hp hC a ha haI
  have hVar := cirCenteredRelativeDensity_calibrates_integrableVariance hν hr Q u hu huQ hp hC a ha haI
  exact ⟨hMarg.1,hMarg.2,hCal.1,hCal.2,hVar⟩

end DufetelleMath.MathematicalFinance
