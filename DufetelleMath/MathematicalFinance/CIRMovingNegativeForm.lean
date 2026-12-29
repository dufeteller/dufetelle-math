/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingNegativeComponents

/-! The moving local equation, including the tail potential, respects the negative part test. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (heavy : Bool) (s : CIRMovingSurfaceAt a₀ a₁ r)
  (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) heavy false
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) heavy α
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) heavy (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) heavy d
local notation "W" => cirMovingFactorCorrection hν hr (j : ℝ) heavy
local notation "T" => cirMovingAffineDrift hν hr (j : ℝ) heavy d
local notation "F" => cirMovingLocalCurrent hν hr j heavy s ξ d α
local notation "N" => cirEnergyNegativePart (j:ℝ) heavy
local notation "Loc" => HasCIRNegativeMask N (fun (u : V) z => S u z)

local notation "E" => cirMovingLocalForm hν hr j heavy s ξ d α
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) heavy

theorem cirMovingLocalCurrent_mask : Loc F := by
  have hh : Loc (fun u => s.halfMap μe (X u)) :=
    (cirMovingComponent_mask (ν := ν) (rate := rate) j heavy 1).mul (fun z => s.a z.1/2)
      (fun u => s.halfMap_ae μe (X u))
  have hc : Loc (fun u => s.crossMap μe ξ (G u)) :=
    (cirMovingVertical_mask hν hr j heavy α).mul (fun z => s.ρ z.1 * Real.sqrt (s.a z.1) * ξ)
      (fun u => s.crossMap_ae μe ξ (G u))
  exact (hh.add hc).add (cirMovingAffineDrift_mask hν hr j heavy d)

theorem cirMovingLocalForm_negativePart (u : V) :
    E u (N u) = -E (N u) (N u) := by
  have h₀ := (cirMovingLocalCurrent_mask hν hr j heavy s ξ d α).inner
    ((cirMovingComponent_mask (ν := ν) (rate := rate) j heavy 1).add
      (cirMovingPriceCorrection_mask hν hr j heavy d)) u
  have h₁ := (cirMovingVertical_mask hν hr j heavy α).inner
    ((cirMovingVertical_mask hν hr j heavy (-α)).add (cirMovingFactorCorrection_mask hν hr j heavy)) u
  rw [cirMovingLocalForm_apply,cirMovingLocalForm_apply,h₀,h₁]
  ring

theorem cirMovingLocalWithPotential_negativePart (L : ℝ) (u : V) :
    (E + (L/2) • P) u (N u) = -(E + (L/2) • P) (N u) (N u) := by
  have hp : P u (N u) = -P (N u) (N u) :=
    (cirMovingHardy_mask hν hr j heavy).inner (cirMovingHardy_mask hν hr j heavy) u
  change E u (N u) + L/2*P u (N u) = -(E (N u) (N u) + L/2*P (N u) (N u))
  rw [cirMovingLocalForm_negativePart,hp]
  ring

end DufetelleMath.MathematicalFinance
