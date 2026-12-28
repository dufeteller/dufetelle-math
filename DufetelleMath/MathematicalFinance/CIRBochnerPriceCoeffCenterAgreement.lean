/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryPricePathJetOrbits
import DufetelleMath.MathematicalFinance.CIRStationaryVerticalScoreClass
import DufetelleMath.MathematicalFinance.CIRPriceCenterEquivalence

/-! Agreement of physical coefficient representatives across price centers. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (j k : ℝ) (heavy : Bool)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" c "]" => cirEnergyMeasure ν rate c heavy
local notation "P[" c "]" => cirBochnerPriceCoefficientWeight hν hr c heavy hT
local notation "coef[" c "," f "]" => P[c] (cirBoundedPriceCoefficientPath c f)

/-- A pointwise affine relation between price profiles transfers to their lifted coefficient classes. -/
theorem cirBochnerPriceCoeff_center_sub_ae
    (f g : C(Θ,BoundedContinuousFunction ℝ ℝ)) (δ : ℝ → ℝ)
    (h : ∀ t x, f t x = g t x+δ x) :
    ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[j], coef[j,f] t z = coef[k,g] t z+δ z.1 := by
  have hAC := Measure.absolutelyContinuous_of_le_smul
    (cirEnergyMeasure_center_le (zero_lt_one.trans hν) hr k j heavy)
  filter_upwards [cirBochnerBoundedPriceCoefficientPath_ae hν hr j heavy hT f,
    cirBochnerBoundedPriceCoefficientPath_ae hν hr k heavy hT g] with t hj hk
  filter_upwards [hj,hAC.ae_eq hk] with z hfj hgk
  exact hfj.trans ((h (projIcc 0 T hT t) z.1).trans (congrArg (fun w : ℝ => w+δ z.1) hgk.symm))

/-- One physical price profile gives equivalent representatives in all bands. -/
theorem cirBochnerPriceCoeff_changeCenter_ae (f : C(Θ,BoundedContinuousFunction ℝ ℝ)) :
    ∀ᵐ t ∂τ, coef[j,f] t =ᵐ[μ[j]] coef[k,f] t := by
  have h := cirBochnerPriceCoeff_center_sub_ae hν hr hT j k heavy f f 0 (fun t x => (add_zero (f t x)).symm)
  filter_upwards [h] with t ht
  filter_upwards [ht] with z hz
  exact hz.trans (add_zero _)

include hr in
/-- The factor-only vertical score has the same representative at every price center. -/
theorem cirStationaryVerticalBochnerTestScore_changeCenter_ae :
    ∀ᵐ t ∂τ, cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy hT t =ᵐ[μ[j]]
      cirStationaryVerticalBochnerTestScore hν (rate := rate) k heavy hT t := by
  have hAC := Measure.absolutelyContinuous_of_le_smul
    (cirEnergyMeasure_center_le (zero_lt_one.trans hν) hr k j heavy)
  filter_upwards [cirStationaryVerticalBochnerTestScore_ae (rate := rate) hν j heavy hT,
    cirStationaryVerticalBochnerTestScore_ae (rate := rate) hν k heavy hT] with t hj hk
  exact hj.trans (hAC.ae_eq hk).symm

end DufetelleMath.MathematicalFinance
