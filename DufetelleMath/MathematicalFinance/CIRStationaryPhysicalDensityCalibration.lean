/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialTraceLaw
import DufetelleMath.MathematicalFinance.CIRCenteredLawIntegrableCalibration
import DufetelleMath.MathematicalFinance.CIRPhysicalPriceCoefficientWeights

/-! From the light energy pivot to the stationary physical law and its calibration. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

/-- The normalized price density is dominated by the central price weight. -/
theorem cirStationaryInitialPriceLaw_le_smul_priceBand {b : ℝ} (hb : 1 ≤ b) :
    let C := (∫ x, cirStationaryRawPriceDensity b x)⁻¹
    cirStationaryInitialPriceLaw b ≤ ENNReal.ofReal C • volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight 0) := by
  intro C
  have hC : 0 ≤ C := inv_nonneg.mpr (integral_nonneg (fun _ => Real.exp_nonneg _))
  have he (x : ℝ) : cirStationaryRawPriceDensity b x ≤ cirPriceBandWeight 0 x := by
    apply Real.exp_le_exp.mpr
    change -b*Real.sqrt (1+x^2) ≤ -Real.sqrt (1+(x-0)^2)
    rw [sub_zero,neg_mul,neg_le_neg_iff]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hb
  let f : ℝ → ℝ≥0∞ := ENNReal.ofReal ∘ cirPriceBandWeight 0
  have hf : Measurable f := (contDiff_cirPriceBandWeight 0).continuous.measurable.ennreal_ofReal
  have hScale : (volume : Measure ℝ).withDensity (ENNReal.ofReal C • f) =
      ENNReal.ofReal C • volume.withDensity f := withDensity_smul _ hf
  rw [show (ENNReal.ofReal C • volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight 0)) =
    ENNReal.ofReal C • volume.withDensity f from rfl,← hScale]
  apply withDensity_mono
  apply ae_of_all _
  intro x
  change ENNReal.ofReal (C*cirStationaryRawPriceDensity b x) ≤ ENNReal.ofReal C*ENNReal.ofReal (cirPriceBandWeight 0 x)
  rw [← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (he x) hC)

/-- The stationary physical reference joint law is dominated by the
central light energy measure with the same probability normalization. -/
theorem cirStationaryInitialTraceLaw_le_smul_lightEnergy {b ν rate : ℝ}
    (hb : 1 ≤ b) (hν : 0 < ν) (hr : 0 < rate) :
    let C := (∫ x, cirStationaryRawPriceDensity b x)⁻¹
    cirStationaryInitialTraceLaw b ν rate ≤ ENNReal.ofReal C • cirEnergyMeasure ν rate 0 false := by
  intro C
  let γ := gammaMeasure ν rate
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight 0)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  rw [cirLightEnergyMeasure_eq_prod]
  change (cirStationaryInitialPriceLaw b).prod γ ≤ ENNReal.ofReal C • w.prod γ
  rw [← Measure.prod_smul_left]
  exact Measure.prod_mono (cirStationaryInitialPriceLaw_le_smul_priceBand hb) le_rfl

/-- The actual scalar price density calibrates a nonnegative centered
relative field with a square-integrable central light pivot. -/
theorem cirStationaryPhysicalDensity_calibrates {b ν rate : ℝ}
    (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (u : ℝ × ℝ → ℝ) (hu : Measurable u)
    (hu₂ : MemLp u 2 (cirEnergyMeasure ν rate 0 false))
    (hpos : ∀ᵐ z ∂cirEnergyMeasure ν rate 0 false, 0 ≤ 1+u z)
    (hcenter : ∀ᵐ x ∂(volume : Measure ℝ), Integrable (fun y => u (x,y)) (gammaMeasure ν rate) ∧
      (∫ y, u (x,y) ∂gammaMeasure ν rate) = 0)
    (a : ℝ → ℝ) (ha : Measurable a) (haI : Integrable a (cirStationaryInitialPriceLaw b)) :
    let γ := gammaMeasure ν rate
    let Q := cirStationaryInitialPriceLaw b
    let ρ := (Q.prod γ).withDensity (fun z => ENNReal.ofReal (1+u z))
    let m (x : ℝ) := ∫ y, y*(1+u (x,y)) ∂γ
    let r (z : ℝ × ℝ) := a z.1/m z.1*z.2
    ρ.map Prod.fst = Q ∧ IsProbabilityMeasure ρ ∧ Integrable r ρ ∧
      (∫ z, |r z| ∂ρ) = ∫ x, |a x| ∂Q ∧
      ρ[r | MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] =ᵐ[ρ] fun z => a z.1 := by
  intro γ Q ρ m r
  let : IsProbabilityMeasure Q := isProbabilityMeasure_cirStationaryInitialPriceLaw hb
  have hab := cirStationaryInitialTraceLaw_le_smul_lightEnergy hb (zero_lt_one.trans hν) hr
  have hAC := Measure.absolutelyContinuous_of_le_smul hab
  have hQ : Q ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _
  have hp : ∀ᵐ z ∂Q.prod γ, 0 ≤ 1+u z := hAC.ae_le hpos
  have huQ : MemLp u 2 (Q.prod γ) := (hu₂.smul_measure ENNReal.ofReal_ne_top).mono_measure hab
  have hC : ∀ᵐ x ∂Q, Integrable (fun y => u (x,y)) γ ∧ (∫ y, u (x,y) ∂γ) = 0 := hQ.ae_le hcenter
  have hMarg := cirCenteredRelativeDensity_priceMarginal (zero_lt_one.trans hν) hr Q u hu hp hC
  have hCal := cirCenteredRelativeDensity_calibratedVariance_integrable hν hr Q u hu huQ hp hC a ha haI
  have hVar := cirCenteredRelativeDensity_calibrates_integrableVariance hν hr Q u hu huQ hp hC a ha haI
  exact ⟨hMarg.1,hMarg.2,hCal.1,hCal.2,hVar⟩

end DufetelleMath.MathematicalFinance
