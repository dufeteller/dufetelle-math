/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenPrice
import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankOutput
import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankInput
import DufetelleMath.MathematicalFinance.CIRMovingTiltRanks
import DufetelleMath.MathematicalFinance.CIRRankProfileLift

/-! Identification of the zero-tilt rank current and its constant-factor profile. -/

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
  (j : ℤ) (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false α
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) false d
local notation "F" => cirMovingLocalCurrent hν hr j false s ξ d α
local notation "P₀" => cirMovingFrozenPrice hν hr j false s d
local notation "P₁" => cirMovingFrozenValue hν hr j false s
local notation "δ" => Real.sqrt (rate/ν)
local notation "Cov" => (∀ x, d.c x / δ = s.ρ x * Real.sqrt (s.a x) * ξ)

local notation "R" => cirRankProfileLift hν hr (j:ℝ)
local notation "K" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).1 0
local notation "Kx" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).2 1
local notation "F₀" => cirMovingPhysicalRank hν hr (j:ℝ) false s d 0 (by linarith)
local notation "D[" h "]" => cirPivotInverseTilt hν (rate := rate) (j:ℝ) false α h
local notation "T[" h "]" => cirEnergyGraph_inverseTilt hν hr (j:ℝ) false α h

theorem cirMovingPhysicalRank_zero_ae (u : V) :
    F₀ u =ᵐ[μe] fun z => s.a z.1/2 * (Real.sqrt (rate*z.2/ν) * Kx u z.1) +
      (d.D z.1*(rate*z.2/ν) + d.c z.1*(ν-rate*z.2)/2) * K u z.1/Real.sqrt (rate*z.2/ν) := by
  have hb : (0:ℝ) ≤ rate/4 := by linarith
  let f := cirMovingRankFlux hν hr (j:ℝ) false 0 le_rfl hb (X u)
  let g := cirMovingStateRank hν hr (j:ℝ) false d 0 le_rfl hb false (S u)
  have he := cirMovingRankFlux_inverseTilt_ae hν hr j false 0 le_rfl hb u
  have hd := cirMovingStateRank_inverseTilt_ae hν hr j false 0 le_rfl d hb u
  rw [cirPivotInverseTilt_zero,cirEnergyGraph_inverseTilt_zero] at he hd
  change (s.halfMap μe f + g : H) =ᵐ[μe] _
  filter_upwards [Lp.coeFn_add (s.halfMap μe f) g,s.halfMap_ae μe f,he,hd] with z h hm hx hy
  exact h.trans (congrArg₂ (·+·) (hm.trans (congrArg (s.a z.1/2 * ·) hx)) hy)

theorem cirMovingRankProfile_components (u : V) :
    (S (R u) =ᵐ[μe] fun z => K u z.1) ∧
    (X (R u) =ᵐ[μe] fun z => Real.sqrt (rate*z.2/ν)*Kx u z.1) ∧
    Y (R u) = 0 := by
  have h := cirRankProfileLift_component_ae hν hr (j:ℝ) u
  exact ⟨h 0,h 1,Lp.ext ((h 2).trans (Lp.coeFn_zero ℝ 2 μe).symm)⟩

end DufetelleMath.MathematicalFinance
