/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeGraphShiftWeakDerivative

/-! At zero displacement the dual price translation fixes every functional on the energy graph. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirShiftWeakGraphGroup cirShiftWeakGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (b : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j b)]
local notation "μ" => cirEnergyMeasure ν rate j b
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)

theorem cirClosedEnergyGraph_priceShiftDual_zero :
    cirClosedEnergyGraph_priceShiftDual hν hr j 0 b = ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ) := by
  ext f v : 2
  change f (cirClosedEnergyGraph_priceShiftAdjoint hν hr j 0 b v) = f v
  apply congrArg f
  apply cirClosedEnergyGraph_state_injective hν hr j b
  apply Lp.ext
  filter_upwards [cirClosedEnergyGraph_priceShiftAdjoint_state_ae hν hr j 0 b v] with z hz
  simpa only [cirPriceShiftWeight,sub_zero,div_self (show cirPriceBandWeight j z.1 ≠ 0 from (Real.exp_pos _).ne'),
    one_mul,Prod.mk.eta] using hz

end DufetelleMath.MathematicalFinance
