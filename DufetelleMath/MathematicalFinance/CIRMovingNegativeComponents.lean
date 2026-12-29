/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingNegativeMask
import DufetelleMath.MathematicalFinance.CIRMovingLocalEnergy

/-! Restriction of all local moving current and test components to the negative set. -/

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

theorem cirMovingComponent_mask (k : Fin 3) :
    Loc (cirClosedEnergyGraph_component ν rate μe k) :=
  fun u => (cirEnergyNegativePart_jet_ae (j:ℝ) heavy u).mono fun _ he => he k

theorem cirMovingHardy_mask : Loc M :=
  (cirMovingComponent_mask (ν := ν) (rate := rate) j heavy 0).mul (fun z => Real.sqrt z.2)
    (cirClosedEnergyGraph_hardyMul_ae hν hr (j:ℝ) heavy false)

theorem cirMovingVertical_mask : Loc G := by
  intro u
  filter_upwards [cirEnergyNegativePart_jet_ae (j:ℝ) heavy u,
    cirMovingClosedVerticalGradient_ae hν hr (j:ℝ) heavy α u,
    cirMovingClosedVerticalGradient_ae hν hr (j:ℝ) heavy α (N u)] with z he hu hn
  rw [hn,hu,he 2,he 0]
  ring

theorem cirMovingPriceCorrection_mask : Loc U :=
  (cirMovingComponent_mask (ν := ν) (rate := rate) j heavy 0).mul
    (fun z => d.score z.1 * Real.sqrt (rate*z.2/ν))
    (cirMovingPriceCorrection_ae hν hr (j:ℝ) heavy d)

theorem cirMovingFactorCorrection_mask : Loc W := by
  intro u
  filter_upwards [cirEnergyNegativePart_jet_ae (j:ℝ) heavy u,
    cirMovingFactorCorrection_ae hν hr (j:ℝ) heavy u,
    cirMovingFactorCorrection_ae hν hr (j:ℝ) heavy (N u)] with z he hu hn
  rw [hn,hu,he 0]
  ring

theorem cirMovingAffineDrift_mask : Loc T := by
  intro u
  filter_upwards [cirEnergyNegativePart_jet_ae (j:ℝ) heavy u,
    cirMovingAffineDrift_ae hν hr (j:ℝ) heavy d u,
    cirMovingAffineDrift_ae hν hr (j:ℝ) heavy d (N u)] with z he hu hn
  rw [hn,hu,he 0]
  ring

end DufetelleMath.MathematicalFinance
