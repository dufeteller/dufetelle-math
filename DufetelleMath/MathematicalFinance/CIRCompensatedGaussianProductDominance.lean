/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianProductLaw
import DufetelleMath.MathematicalFinance.CIRStationaryPhysicalDensityCalibration

/-! Physical domination of the compensated Gaussian product by the central light energy weight. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1850000

namespace DufetelleMath.MathematicalFinance

private theorem compensatedGaussian_integrable_exp_abs_bound (v : ℝ≥0) :
    let P := gaussianReal ((v : ℝ)/2) v
    Integrable (fun y => Real.exp |y|) P ∧
      (∫ y, Real.exp |y| ∂P) ≤ Real.exp v+1 := by
  intro P
  have hPlus : Integrable Real.exp P := by
    simpa only [one_mul] using integrable_exp_mul_gaussianReal (μ := (v : ℝ)/2) (v := v) 1
  have hMinus : Integrable (fun y => Real.exp (-y)) P := by
    simpa only [neg_one_mul] using integrable_exp_mul_gaussianReal (μ := (v : ℝ)/2) (v := v) (-1)
  have hBound (y : ℝ) : Real.exp |y| ≤ Real.exp y+Real.exp (-y) := by
    rcases le_or_gt 0 y with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg h]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hI : Integrable (fun y => Real.exp |y|) P :=
    (hPlus.add hMinus).mono' ((Real.continuous_exp.comp continuous_abs).aestronglyMeasurable)
      (ae_of_all _ (fun y => by simpa only [Real.norm_of_nonneg (Real.exp_nonneg _),Pi.add_apply] using hBound y))
  have hPosMean : (∫ y, Real.exp y ∂P) = Real.exp v := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := (v : ℝ)/2) (v := v)) 1
    change (∫ y, Real.exp (1*y) ∂P) = Real.exp ((v : ℝ)/2*1+(v : ℝ)*1^2/2) at h
    simpa only [show (v : ℝ)/2*1+(v : ℝ)*1^2/2 = v by ring,one_mul] using h
  have hNegMean : (∫ y, Real.exp (-y) ∂P) = 1 := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := (v : ℝ)/2) (v := v)) (-1)
    change (∫ y, Real.exp (-1*y) ∂P) = Real.exp ((v : ℝ)/2*(-1)+(v : ℝ)*(-1)^2/2) at h
    simpa [show (v : ℝ)/2*(-1)+(v : ℝ)*(-1)^2/2 = 0 by ring] using h
  refine ⟨hI,(integral_mono hI (hPlus.add hMinus) hBound).trans_eq ?_⟩
  change (∫ y, Real.exp y+Real.exp (-y) ∂P) = _
  rw [integral_add hPlus hMinus,hPosMean,hNegMean]

/-- The compensated price density is bounded by the central price weight with an explicit Gaussian factor. -/
theorem cirGaussianCompensatedPriceDensity_le_priceBand {b : ℝ} (hb : 1 ≤ b) (v : ℝ≥0) (x : ℝ) :
    let C := (∫ z, cirStationaryRawPriceDensity b z)⁻¹
    cirGaussianCompensatedPriceDensity b v x ≤ C*(Real.exp v+1)*cirPriceBandWeight 0 x := by
  intro C
  let P := gaussianReal ((v : ℝ)/2) v
  let q := cirStationaryPriceDensity b
  let w := cirPriceBandWeight 0
  have hC : 0 ≤ C := inv_nonneg.mpr (integral_nonneg (fun _ => Real.exp_nonneg _))
  have hw : 0 ≤ w x := (Real.exp_nonneg _)
  have hRaw (z : ℝ) : q z ≤ C*w z := by
    change C*cirStationaryRawPriceDensity b z ≤ C*w z
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    rw [sub_zero,neg_mul,neg_le_neg_iff]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hb
  obtain ⟨hyI,hy⟩ := compensatedGaussian_integrable_exp_abs_bound v
  change (∫ y, q (x+y) ∂P) ≤ _
  calc
    _ ≤ ∫ y, (C*w x)*Real.exp |y| ∂P := by
      apply integral_mono (integrable_cirStationaryPriceDensity_translate hb P x) (hyI.const_mul _)
      intro y
      exact (hRaw (x+y)).trans ((mul_le_mul_of_nonneg_left (cirPriceBandWeight_translate_le 0 x y) hC).trans_eq (by ring))
    _ = (C*w x)*(∫ y, Real.exp |y| ∂P) := integral_const_mul _ _
    _ ≤ (C*w x)*(Real.exp v+1) := mul_le_mul_of_nonneg_left hy (mul_nonneg hC hw)
    _ = _ := by ring

/-- On any bounded variance range the compensated joint law is dominated by the same light energy measure. -/
theorem cirGaussianCompensatedJointLaw_le_smul_lightEnergy {b ν rate : ℝ}
    (hb : 1 ≤ b) (hν : 0 < ν) (hr : 0 < rate) {v V : ℝ≥0} (hv : v ≤ V) :
    let C := (∫ z, cirStationaryRawPriceDensity b z)⁻¹*(Real.exp V+1)
    cirGaussianCompensatedJointLaw b ν rate v ≤ ENNReal.ofReal C • cirEnergyMeasure ν rate 0 false := by
  intro C
  let γ := gammaMeasure ν rate
  let W := (volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ cirPriceBandWeight 0)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  have h0 : 0 ≤ (∫ z, cirStationaryRawPriceDensity b z)⁻¹ := inv_nonneg.mpr (integral_nonneg (fun _ => Real.exp_nonneg _))
  have hC : 0 ≤ C := mul_nonneg h0 (by positivity)
  have hBound (x : ℝ) : cirGaussianCompensatedPriceDensity b v x ≤ C*cirPriceBandWeight 0 x :=
    (cirGaussianCompensatedPriceDensity_le_priceBand hb v x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (Real.exp_le_exp.mpr hv) le_rfl) h0)
        (Real.exp_nonneg _))
  have hPrice : cirGaussianCompensatedPriceLaw b v ≤ ENNReal.ofReal C • W := by
    have hW : Measurable (ENNReal.ofReal ∘ cirPriceBandWeight 0) :=
      (contDiff_cirPriceBandWeight 0).continuous.measurable.ennreal_ofReal
    change _ ≤ ENNReal.ofReal C • (volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ cirPriceBandWeight 0)
    rw [← withDensity_smul _ hW]
    apply withDensity_mono
    exact ae_of_all _ fun x => by
      change ENNReal.ofReal (cirGaussianCompensatedPriceDensity b v x) ≤ ENNReal.ofReal C*ENNReal.ofReal (cirPriceBandWeight 0 x)
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hBound x)
  rw [cirLightEnergyMeasure_eq_prod]
  change (cirGaussianCompensatedPriceLaw b v).prod γ ≤ ENNReal.ofReal C • W.prod γ
  rw [← Measure.prod_smul_left]
  exact Measure.prod_mono hPrice le_rfl

end DufetelleMath.MathematicalFinance
