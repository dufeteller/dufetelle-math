/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMixedPair
import DufetelleMath.MathematicalFinance.CIRMovingPricePair
import DufetelleMath.MathematicalFinance.CIRMovingReferenceOrbit

/-! Weak local form of the moving exponential reference in the two-component source convention. -/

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

local notation "E" => cirMovingLocalForm hν hr j false s ξ d α
local notation "C[" h "]" => cirMovingReferenceGraph hν hr (j:ℝ) false h

/-- At the reference, the conjugated factor gradient vanishes and the
mixed price current is exactly the vertical source for the unit profile. -/
theorem cirMovingReference_exchange (ha : 0 ≤ α) (hb : α ≤ rate/4) (hc : Cov)
    {q : ℝ → ℝ} {Q : ℝ} (hq : Continuous q)
    (hl : ∀ x, d.score x = cirPriceBandScore (j:ℝ) x - q x) (hQ : ∀ x, |q x| ≤ Q)
    (f g : H)
    (hf : IsCIRMovingPriceFlux hν hr j s d (fun _ => 1) C[hb] f)
    (hg : IsCIRMovingMixedFlux (ν:=ν) (rate:=rate) j d (fun _ => 1) q C[hb] g)
    (v : V) : ⟪f,X v + U v⟫_ℝ + ⟪g,Z v⟫_ℝ = E C[hb] v := by
  have h₁ (x : ℝ) : |(1:ℝ)| ≤ 1 ∧ |deriv (fun _ : ℝ => (1:ℝ)) x| ≤ 1 := by simp
  have h₂ : (F C[hb]-P₀ C[hb] : H) =ᵐ[μe] fun z => (1:ℝ) * (F C[hb] z-P₀ C[hb] z) := by
    simpa only [one_mul] using! Lp.coeFn_sub (F C[hb]) (P₀ C[hb])
  have hg' := cirMovingMixedPair hν hr j s ξ d α ha hc
    (p:=fun _ => 1) contDiff_const hq hl hQ h₁ C[hb] _ g h₂ hg v
  have hf' : f = P₀ C[hb] := by
    apply Lp.ext
    filter_upwards [hf] with z h
    simpa only [deriv_const,one_mul,zero_mul,add_zero] using h
  rw [hg',hf',← inner_add_left,add_sub_cancel,cirMovingLocalForm_apply,
    cirMovingReferenceGraph_vertical,inner_zero_left,mul_zero,add_zero]

end DufetelleMath.MathematicalFinance
