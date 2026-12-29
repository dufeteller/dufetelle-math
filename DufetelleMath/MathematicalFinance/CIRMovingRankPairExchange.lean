/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankPairZero

/-! Recovery of the rank load on the conjugated graph from the two physical fluxes. -/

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

local notation "Price" => IsCIRMovingPriceFlux hν hr j s d
local notation "Mixed" => IsCIRMovingMixedFlux (ν:=ν) (rate:=rate) j d
local notation "G₀" => cirMovingClosedVerticalGradient hν hr (j:ℝ) false 0
local notation "Z₀" => cirMovingClosedVerticalGradient hν hr (j:ℝ) false (-(0:ℝ))
local notation "Lo[" h "]" => cirMovingPhysicalRankLoad hν hr (j:ℝ) false s d α h
local notation "Lo₀" => cirMovingRankLoad hν hr (j:ℝ) false s d 0 le_rfl (by linarith)

/-- Testing on the dense range of the inverse tilt allows the profile and
the two source components to be compared in the original gamma measure. -/
theorem cirMovingRankPair_exchange (ha : 0 ≤ α) (hb : α ≤ rate/4)
    {q : ℝ → ℝ} {Q : ℝ} (hq : Continuous q)
    (hl : ∀ x, d.score x = cirPriceBandScore (j:ℝ) x - q x) (hQ : ∀ x, |q x| ≤ Q)
    (u : V) (f g : H)
    (hf : Price (fun _ => 1) (R u) (D[ha] f))
    (hg : Mixed (fun _ => 1/2) q (R u) (D[ha] g)) (v : V) :
    ⟪f,X v + U v⟫_ℝ + ⟪g,Z v⟫_ℝ = Lo[hb] u v := by
  have hc : Continuous (fun w : V => ⟪f,X w + U w⟫_ℝ + ⟪g,Z w⟫_ℝ) :=
    (continuous_const.inner (𝕜 := ℝ) ((X).continuous.add (U).continuous)).add
      (continuous_const.inner (𝕜 := ℝ) (Z).continuous)
  refine (denseRange_cirEnergyGraph_inverseTilt hν hr (j:ℝ) false α ha).induction_on v
    (isClosed_eq hc (Lo[hb] u).continuous) ?_
  intro w
  change ⟪f,X (T[ha] w) + U (T[ha] w)⟫_ℝ + ⟪g,Z (T[ha] w)⟫_ℝ = Lo[hb] u (T[ha] w)
  rw [cirMovingPhysicalRankLoad_cancel,cirEnergyGraph_inverseTilt_horizontal,
    cirEnergyGraph_inverseTilt_priceCorrection,cirEnergyGraph_inverseTilt_vertical_test,← map_add,
    cirPivotInverseTilt_symmetric,cirPivotInverseTilt_symmetric]
  exact cirMovingRankPair_zero hν hr j s d hq hl hQ u _ _ hf hg w

end DufetelleMath.MathematicalFinance
