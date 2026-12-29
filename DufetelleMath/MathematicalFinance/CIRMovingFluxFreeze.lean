/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFluxDecomposition
import DufetelleMath.MathematicalFinance.CIRMovingRankCancellation

/-! Eliminate the projected feedback from the actual signed flux and recover the frozen equation. -/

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
  (j : ℤ) (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
variable {ε : ℝ} (m : CIRMovingIncrementAt ε) (t : ℝ)
local notation "α" => (R-L*t)
variable (hb : cirMovingPrincipalRadius hν hr a₀ a₁ r -
  cirMovingCommonSpeed hν hr a₀ a₁ r B ξ * t ≤ rate/4)
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false α
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) false d
local notation "F" => cirMovingLocalCurrent hν hr j false s ξ d α
local notation "P₀" => cirMovingFrozenPrice hν hr j false s d
local notation "P₁" => cirMovingFrozenValue hν hr j false s
local notation "δ" => Real.sqrt (rate/ν)
local notation "Cov" => (∀ x, d.c x / δ = s.ρ x * Real.sqrt (s.a x) * ξ)

local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false
local notation "E" => cirMovingLocalForm hν hr j false s ξ d α
local notation "I" => cirMovingCurrentIncrement hν hr j false s ξ d α m
local notation "C" => cirMovingReferenceGraph hν hr (j:ℝ) false hb
local notation "Price" => IsCIRMovingPriceFlux hν hr j s d
local notation "Mixed" => IsCIRMovingMixedFlux (ν:=ν) (rate:=rate) j d

local notation "Lo" => cirMovingPhysicalRankLoad hν hr (j:ℝ) false s d α hb

/-- Local light equation with projected feedback, before cancellation. -/
def IsCIRMovingRankBalance (x u : V) (w : V →L[ℝ] ℝ) (f : H × H) : Prop :=
  ∀ v : V, w v + E x v + L/2*P x v - Lo u v =
    ⟪f.1,X v + U v⟫_ℝ + ⟪f.2,Z v⟫_ℝ

/-- Eliminate both signed rank components and add the reference equation. -/
theorem cirMovingFluxDecomposition_freeze (ha : 0 ≤ α) (hc : Cov) {q : ℝ → ℝ} {Q N : ℝ}
    (hp : ContDiff ℝ 1 m.q) (hq : Continuous q)
    (hl : ∀ x, d.score x = cirPriceBandScore (j:ℝ) x - q x)
    (hQ : ∀ x, |q x| ≤ Q) (hm : ∀ x, |deriv m.q x| ≤ N)
    (x u : V) (w : V →L[ℝ] ℝ) (f : H × H)
    (hf : IsCIRMovingFluxDecomposition hν hr j s d α hb q m.p m.q x u f)
    (he : IsCIRMovingRankBalance hν hr j s ξ d t hb x u w f) :
    IsCIRMovingFrozenBalance (ξ:=ξ) hν hr j false s d m t hb x w := by
  obtain ⟨z,p,g,k,hs,h₀,h₁,h₂,h₃,h₄⟩ := hf
  refine cirMovingSignedBalance_freeze hν hr j s ξ d m t hb ha hc hp hq hl hQ hm
    x w z.1 z.2 (p+g).1 (p+g).2 h₀ h₁ h₂ h₃ ?_
  refine cirMovingRankCancellation hν hr j s ξ d t hb ha hq hl hQ x u w _ _ k.1 k.2 h₄ ?_
  intro v
  have hv := he v
  rw [hs] at hv
  change _ = ⟪-((z.1+(p+g).1)+k.1),X v + U v⟫_ℝ +
    ⟪-((z.2+(p+g).2)+k.2),Z v⟫_ℝ at hv
  rwa [inner_neg_left,inner_neg_left,← neg_add] at hv

end DufetelleMath.MathematicalFinance
