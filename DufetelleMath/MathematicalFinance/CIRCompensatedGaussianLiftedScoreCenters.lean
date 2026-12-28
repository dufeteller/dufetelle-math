/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerPriceCoeffCenterAgreement
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalCoefficientIdentities
import DufetelleMath.MathematicalFinance.CIRStationaryLightBochnerAgreement

/-! Center transport of the compensated physical test score in each Bochner coefficient space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {a b ν rate T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "L[" j "]" =>
  cirBoundedPriceCoefficientPath j (cirGaussianCompensatedOperatorPriceScorePath (T := T) ha hb j)

/-- The compensated physical Bochner test score gains exactly the band score difference after recentering. -/
theorem cirCompensatedGaussianLiftedOperatorScore_changeCenter_ae (j k : ℝ) (heavy : Bool) :
    ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[j,heavy],
      cirBochnerPriceCoefficientWeight hν hr j heavy hT L[j] t z =
        cirBochnerPriceCoefficientWeight hν hr k heavy hT L[k] t z+
          cirPriceBandScore j z.1-cirPriceBandScore k z.1 := by
  have h := cirBochnerPriceCoeff_center_sub_ae hν hr hT j k heavy
    (cirGaussianCompensatedOperatorPriceScorePath (T := T) ha hb j)
    (cirGaussianCompensatedOperatorPriceScorePath (T := T) ha hb k)
    (fun x => cirPriceBandScore j x-cirPriceBandScore k x)
    (fun t x => (cirGaussianCompensatedOperatorPriceScorePath_changeCenter ha hb j k t x).trans
      (add_sub_assoc _ _ _))
  filter_upwards [h] with t ht
  filter_upwards [ht] with z hz
  exact hz.trans (add_sub_assoc _ _ _).symm

/-- The light operator's lift has the same signed center relation. -/
theorem cirCompensatedGaussianLightOperatorScore_changeCenter_ae (j k : ℝ) :
    ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[j,false],
      cirLightBochnerPriceCoefficient hν hr j hT L[j] t z =
        cirLightBochnerPriceCoefficient hν hr k hT L[k] t z+
          cirPriceBandScore j z.1-cirPriceBandScore k z.1 := by
  simpa only [cirBochnerPriceCoefficientWeight_light] using
    cirCompensatedGaussianLiftedOperatorScore_changeCenter_ae ha hb hν hr hT j k false

/-- A common bounded continuous profile has equivalent representatives in the complete light operator. -/
theorem cirBochnerLightPriceCoeff_changeCenter_ae (j k : ℝ)
    (f : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ)) :
    ∀ᵐ t ∂τ, cirLightBochnerPriceCoefficient hν hr j hT (cirBoundedPriceCoefficientPath j f) t =ᵐ[μ[j,false]]
      cirLightBochnerPriceCoefficient hν hr k hT (cirBoundedPriceCoefficientPath k f) t := by
  simpa only [cirBochnerPriceCoefficientWeight_light] using
    cirBochnerPriceCoeff_changeCenter_ae hν hr hT j k false f

end DufetelleMath.MathematicalFinance
