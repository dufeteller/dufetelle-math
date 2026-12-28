/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerPriceCoeffCenterAgreement
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceCoefficientPaths
import DufetelleMath.MathematicalFinance.CIRStationaryLightBochnerAgreement

/-! Center transport of the stationary physical test score in each Bochner coefficient space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {b ν rate T : ℝ} (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "L[" j "]" =>
  cirBoundedPriceCoefficientPath j (cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) j)

/-- The stationary physical Bochner test score gains exactly the band score difference after recentering. -/
theorem cirStationaryInitialPriceLiftedOperatorScore_changeCenter_ae (j k : ℝ) (heavy : Bool) :
    ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[j,heavy],
      cirBochnerPriceCoefficientWeight hν hr j heavy hT L[j] t z =
        cirBochnerPriceCoefficientWeight hν hr k heavy hT L[k] t z+
          cirPriceBandScore j z.1-cirPriceBandScore k z.1 := by
  have h := cirBochnerPriceCoeff_center_sub_ae hν hr hT j k heavy
    (cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) j)
    (cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) k)
    (fun x => cirPriceBandScore j x-cirPriceBandScore k x)
    (fun t x => (cirStationaryOperatorPriceScorePath_changeCenter hb j k t x).trans
      (add_sub_assoc _ _ _))
  filter_upwards [h] with t ht
  filter_upwards [ht] with z hz
  exact hz.trans (add_sub_assoc _ _ _).symm

/-- The light operator's lift has the same signed center relation. -/
theorem cirStationaryInitialPriceLightOperatorScore_changeCenter_ae (j k : ℝ) :
    ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[j,false],
      cirLightBochnerPriceCoefficient hν hr j hT L[j] t z =
        cirLightBochnerPriceCoefficient hν hr k hT L[k] t z+
          cirPriceBandScore j z.1-cirPriceBandScore k z.1 := by
  simpa only [cirBochnerPriceCoefficientWeight_light] using
    cirStationaryInitialPriceLiftedOperatorScore_changeCenter_ae hb hν hr hT j k false

end DufetelleMath.MathematicalFinance
