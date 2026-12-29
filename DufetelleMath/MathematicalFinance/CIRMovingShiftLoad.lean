/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingShiftTest

/-! Covariance of the two-source load in both weights. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (h : ℝ) (b : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) b)]

local notation "ν₀" => zero_lt_one.trans hν
local notation "μ" => cirEnergyMeasure ν rate (j:ℝ) b
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j:ℝ) b false
local notation "P" => cirClosedEnergyGraph_priceShift ν₀ hr (j:ℝ) h b
local notation "Q" => cirClosedEnergyGraph_priceShiftAdjoint hν hr (j:ℝ) h b
local notation "D" => cirClosedEnergyGraph_priceShiftDual hν hr (j:ℝ) h b
local notation "L" => cirPriceShiftLp (E := ℝ) ν₀ hr (j:ℝ) h b
local notation "W" => cirPriceShiftWeight (j:ℝ) h
local notation "U[" d "]" => cirMovingPriceCorrection hν hr (j:ℝ) b d
local notation "Z" => cirMovingFactorCorrection hν hr (j:ℝ) b
local notation "G[" a "]" => cirMovingClosedVerticalGradient hν hr (j:ℝ) b a
local notation "co" => cirClosedEnergyGraph_priceShift_component_ae ν₀ hr (j:ℝ) h b
local notation "adj" => cirClosedEnergyGraph_priceShiftAdjoint_component_ae hν hr (j:ℝ) h b
local notation "ac" => quasiMeasurePreserving_cirPriceShift ν₀ hr (j:ℝ) h b

theorem cirMovingFluxLoad_priceShift (d : CIRMovingDriftAt B) (α : ℝ) (f : H × H) :
    D (cirMovingFluxLoad hν hr j b d α f) =
      cirMovingFluxLoad hν hr j b (d.priceShift j h) α (L f.1,L f.2) := by
  ext v
  change cirMovingFluxLoad hν hr j b d α f (Q v) = _
  rw [cirMovingFluxLoad_apply,cirMovingFluxLoad_apply]
  exact congrArg₂ (· + ·)
    (cirMovingShift_inner hν hr (j:ℝ) h b f.1 _ _ (cirMovingShift_horizontal hν hr (j:ℝ) h b d v))
    (cirMovingShift_inner hν hr (j:ℝ) h b f.2 _ _ (cirMovingShift_vertical hν hr (j:ℝ) h b α v))

end DufetelleMath.MathematicalFinance
