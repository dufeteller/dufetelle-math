/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingShiftState
import DufetelleMath.MathematicalFinance.CIRMovingCenterMoments

/-! Original gamma moments of translated light fields. -/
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

open private volume_ac_priceMomentWeight from DufetelleMath.MathematicalFinance.CIRTimeFactorMomentCenters

omit [IsLocallyFiniteMeasure μ] in
theorem cirMovingShift_pairing {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 (gammaMeasure ν rate))
    (u v : H) (hv : v =ᵐ[μ] fun z => u (z.1+h,z.2)) :
    cirPivotFactorPairing hν hr (j:ℝ) b hψ v =ᵐ[volume]
      fun x => cirPivotFactorPairing hν hr (j:ℝ) b hψ u (x+h) := by
  let _ : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure ν₀ hr
  have he := Measure.ae_ae_of_ae_prod ((Measure.absolutelyContinuous_of_le
    (cirLightMeasure_le hν hr (j:ℝ) b)).ae_eq hv)
  apply (volume_ac_priceMomentWeight j).ae_eq
  filter_upwards [cirPivotFactorPairing_ae hν hr b j hψ v,
    (cirPriceBandMeasure_quasiMeasurePreserving_add (j:ℝ) h).ae_eq_comp
      (cirPivotFactorPairing_ae hν hr b j hψ u),he] with x hx hx' hxy
  simp only [Function.comp_apply] at hx'
  rw [hx,hx']
  exact integral_congr_ae (hxy.mono fun y hy => congrArg (ψ y * ·) hy)

local notation "R" => cirMovingRankObservation hν hr (j:ℝ) b 0 le_rfl
local notation "N" => cirMovingStateMoment hν hr (j:ℝ) b 0 le_rfl

theorem cirMovingRankObservation_priceShift (u : V) :
    R (X (P u)) =ᵐ[volume] fun x => R (X u) (x+h) :=
  cirMovingShift_pairing hν hr j h b
    (memLp_cirMovingRankProfile_light ν₀ hr (-(0:ℝ)) (by linarith)) _ _ (co 1 u)

theorem cirMovingStateMoment_priceShift (u : V) :
    N (S (P u)) =ᵐ[volume] fun x => N (S u) (x+h) := by
  have he := co 0 (cirEnergyGraph_inverseTilt hν hr (j:ℝ) b 0 le_rfl u)
  rw [← cirMovingShift_inverseTilt,cirEnergyGraph_inverseTilt_state,
    cirEnergyGraph_inverseTilt_state] at he
  exact cirMovingShift_pairing hν hr j h b (cirGammaFactorMoment_memLp hν hr).1 _ _ he

end DufetelleMath.MathematicalFinance
