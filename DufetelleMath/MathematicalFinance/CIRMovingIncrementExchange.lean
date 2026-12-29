/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMixedPair
import DufetelleMath.MathematicalFinance.CIRMovingPricePair

/-! The two source components yield exactly the perturbation of the frozen weak form. -/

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

variable {ε : ℝ} (m : CIRMovingIncrementAt ε)
local notation "I" => cirMovingCurrentIncrement hν hr j false s ξ d α m
local notation "A" => cirMovingPriceMap μe m.hq m.q_bound

/-- The signed horizontal and vertical increments of the nonlinear
profile agree with the horizontal perturbation of the frozen form. -/
theorem cirMovingIncrement_exchange (ha : 0 ≤ α) (hc : Cov) {q : ℝ → ℝ} {Q N : ℝ}
    (hp : ContDiff ℝ 1 m.q) (hq : Continuous q)
    (hl : ∀ x, d.score x = cirPriceBandScore (j:ℝ) x - q x)
    (hQ : ∀ x, |q x| ≤ Q) (hm : ∀ x, |deriv m.q x| ≤ N)
    (u : V) (f g : H)
    (hf : IsCIRMovingPriceFlux hν hr j s d m.p u f)
    (hg : IsCIRMovingMixedFlux (ν:=ν) (rate:=rate) j d m.q q u g)
    (v : V) : ⟪f,X v + U v⟫_ℝ + ⟪g,Z v⟫_ℝ = ⟪I u,X v + U v⟫_ℝ := by
  have hb (x : ℝ) : |m.q x| ≤ max ε N ∧ |deriv m.q x| ≤ max ε N :=
    ⟨(m.q_bound x).trans (le_max_left _ _),(hm x).trans (le_max_right _ _)⟩
  have h := cirMovingMixedPair hν hr j s ξ d α ha hc hp hq hl hQ hb u
    (A (F u-P₀ u)) g (cirMovingMixedMultiplier_ae hν hr j s ξ d α m u) hg v
  rw [h,← inner_add_left,cirMovingCurrentIncrement_pair hν hr j s ξ d α m u f hf]

end DufetelleMath.MathematicalFinance
