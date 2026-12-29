/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingShiftRank
import DufetelleMath.MathematicalFinance.CIRMovingShiftDiagonal

/-! The translated rank feedback acts on the physical deviation. The tilt radius and speed are held fixed. -/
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

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B) (α l : ℝ)
  (ha : 0 ≤ α) (hb : α ≤ rate/4)
local notation "V₀" => (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate (j:ℝ) false) : Type)
local notation "P₀" => cirClosedEnergyGraph_priceShift ν₀ hr (j:ℝ) h false
local notation "D₀" => cirClosedEnergyGraph_priceShiftDual hν hr (j:ℝ) h false
local notation "E" => cirMovingShiftDeviationAt hν hr j α ha

noncomputable def cirMovingShiftRankAt : V₀ →L[ℝ] V →L[ℝ] ℝ :=
  (cirMovingPhysicalRankLoad hν hr (j:ℝ) b s d α hb).comp E

local notation "F[" a "," e "]" => cirMovingShiftRankAt hν hr j b a e α ha hb

theorem cirMovingShiftRankAt_priceShift (u : V₀) :
    F[s.priceShift h,d.priceShift j h] (P₀ u) = D (F[s,d] u) := by
  let R := cirMovingPhysicalRankLoad hν hr (j:ℝ) b (s.priceShift h) (d.priceShift j h) α hb
  refine (congrArg R (cirMovingShiftDeviationAt_priceShift hν hr j h α ha u)).trans ?_
  exact ContinuousLinearMap.ext fun v =>
    (cirMovingPhysicalRankLoad_priceShift hν hr j h b s d α hb (E u) v).symm

noncomputable def cirMovingShiftLightAt : V₀ →L[ℝ] V₀ →L[ℝ] ℝ :=
  cirMovingShiftLocalAt hν hr j false s ξ d α l - cirMovingShiftRankAt hν hr j false s d α ha hb

local notation "A[" a "," e "]" => cirMovingShiftLightAt hν hr j a ξ e α l ha hb

omit [IsLocallyFiniteMeasure μ] in
theorem cirMovingShiftLightAt_priceShift (u : V₀) :
    A[s.priceShift h,d.priceShift j h] (P₀ u) = D₀ (A[s,d] u) :=
  (congrArg₂ (· - ·)
    (cirMovingShiftLocalAt_priceShift hν hr j h false s ξ d α l u)
    (cirMovingShiftRankAt_priceShift hν hr j h false s d α ha hb u)).trans
    (map_sub (D₀) (cirMovingShiftLocalAt hν hr j false s ξ d α l u)
      (cirMovingShiftRankAt hν hr j false s d α ha hb u)).symm

end DufetelleMath.MathematicalFinance
