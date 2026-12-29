/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankPairExchange

/-! The two pure rank fluxes after removal of the time-dependent tilt. -/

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

/-- The paired rank data use the same factor-dependent exponential as
the source, and the same two price moments as the physical rank operator. -/
def IsCIRMovingRankValues (q : ℝ → ℝ) (u : V) (f g : H) : Prop :=
  (f =ᵐ[μe] fun z => (s.a z.1/2*δ*Kx u z.1 + d.D z.1*δ*K u z.1) *
    (Real.exp (α*z.2/2)*Real.sqrt z.2)) ∧
  (g =ᵐ[μe] fun z => (d.c z.1*(Kx u z.1/2) +
    (deriv d.c z.1 + d.c z.1*q z.1)*(K u z.1/2)) * (Real.exp (α*z.2/2)*Real.sqrt z.2))

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)] in
theorem cirMovingUntiltRoot_ae (ha : 0 ≤ α) (f : H) {k : ℝ → ℝ}
    (hf : f =ᵐ[μe] fun z => k z.1 * (Real.exp (α*z.2/2)*Real.sqrt z.2)) :
    D[ha] f =ᵐ[μe] fun z => k z.1 * Real.sqrt z.2 := by
  filter_upwards [cirPivotInverseTilt_ae hν (j:ℝ) false α ha f,hf] with z h he
  rw [h,he,mul_left_comm,← mul_assoc (Real.exp _),← Real.exp_add,
    show -α/2*z.2 + α*z.2/2 = 0 by ring,Real.exp_zero,one_mul]

theorem cirMovingRankValues_price (ha : 0 ≤ α) {q : ℝ → ℝ} (u : V) (f g : H)
    (h : IsCIRMovingRankValues hν hr j s d α q u f g) :
    Price (fun _ => 1) (R u) (D[ha] f) := by
  have he := cirMovingRankProfile_components hν hr j u
  filter_upwards [cirMovingUntiltRoot_ae hν j α ha f (k := fun x =>
    s.a x/2*δ*Kx u x + d.D x*δ*K u x) h.1,cirMovingFrozenPrice_ae hν hr j false s d (R u),
    he.1,he.2.1] with z h₁ h₂ hs hx
  have hm : Real.sqrt (rate*z.2/ν) = δ * Real.sqrt z.2 := by
    rw [← Real.sqrt_mul (div_pos hr (zero_lt_one.trans hν)).le,show rate/ν*z.2 = rate*z.2/ν by ring]
  rw [h₁,h₂,hs,hx,hm,deriv_const]
  ring

private theorem rank_value_mixed_scalar {r : ℝ} (hr : r ≠ 0) (c d y k l : ℝ) :
    (c*(l/2)+d*(k/2))*y =
      c*(1/2)/r*(r*y*l)+(c*0+d*(1/2))*y*k := by
  field_simp
  ring

theorem cirMovingRankValues_mixed (ha : 0 ≤ α) {q : ℝ → ℝ} (u : V) (f g : H)
    (h : IsCIRMovingRankValues hν hr j s d α q u f g) :
    Mixed (fun _ => 1/2) q (R u) (D[ha] g) := by
  have he := cirMovingRankProfile_components hν hr j u
  filter_upwards [cirMovingUntiltRoot_ae hν j α ha g (k := fun x =>
    d.c x*(Kx u x/2)+(deriv d.c x+d.c x*q x)*(K u x/2)) h.2,he.1,he.2.1] with z h₁ hs hx
  have hm : Real.sqrt (rate*z.2/ν) = δ * Real.sqrt z.2 := by
    rw [← Real.sqrt_mul (div_pos hr (zero_lt_one.trans hν)).le,show rate/ν*z.2 = rate*z.2/ν by ring]
  have hδ := (Real.sqrt_pos.mpr (div_pos hr (zero_lt_one.trans hν))).ne'
  rw [h₁,hs,hx,hm,deriv_const]
  exact rank_value_mixed_scalar hδ _ _ _ _ _

end DufetelleMath.MathematicalFinance
