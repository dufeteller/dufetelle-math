/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredProjectionPriceShift
import DufetelleMath.MathematicalFinance.CIRMovingShiftLocal
import DufetelleMath.MathematicalFinance.CIRMovingFullRank

/-! Separate the tilt and speed from the price coefficients when translating the operator. -/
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

variable (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B) (α l : ℝ)

noncomputable def cirMovingShiftLocalAt : V →L[ℝ] V →L[ℝ] ℝ :=
  cirMovingLocalForm hν hr j b s ξ d α + (l/2) • cirMovingTailPotential hν hr (j:ℝ) b

local notation "A[" a "," e "]" => cirMovingShiftLocalAt hν hr j b a ξ e α l

theorem cirMovingShiftLocalAt_priceShift (u : V) :
    A[s.priceShift h,d.priceShift j h] (P u) = D (A[s,d] u) := by
  ext v
  change _ = A[s,d] u (Q v)
  simp only [cirMovingShiftLocalAt,add_apply,smul_apply]
  rw [cirMovingLocalForm_priceShift hν hr j h b s ξ d α,
    cirMovingTailPotential_priceShift]

section Deviation
variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)] (ha : 0 ≤ α)
local notation "V₀" => (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate (j:ℝ) false) : Type)
local notation "P₀" => cirClosedEnergyGraph_priceShift ν₀ hr (j:ℝ) h false
local notation "C" => cirClosedConstantMeanLift hν hr (j:ℝ) false
local notation "T" => cirEnergyGraph_inverseTilt hν hr (j:ℝ) false α ha

noncomputable def cirMovingShiftDeviationAt : V₀ →L[ℝ] V₀ :=
  T - (C).comp T

local notation "E" => cirMovingShiftDeviationAt hν hr j α ha

omit [IsLocallyFiniteMeasure μ] in
theorem cirMovingShiftDeviationAt_priceShift (u : V₀) :
    E (P₀ u) = P₀ (E u) := by
  have he := cirMovingShift_inverseTilt hν hr (j:ℝ) h false α ha u
  have hc := DFunLike.congr_fun (cirClosedConstantMeanLift_comp_priceShift hν hr (j:ℝ) h false) (T u)
  exact (congrArg₂ (· - ·) he ((congrArg C he).trans hc)).trans
    (map_sub (P₀) (T u) (C (T u))).symm
end Deviation

end DufetelleMath.MathematicalFinance
