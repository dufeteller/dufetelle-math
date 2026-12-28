/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTiltRanks
import DufetelleMath.MathematicalFinance.CIRLightFluxMarginalZero

/-! Exact transport of the horizontal current, including both rank
corrections, back to the original light physical weight. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B)
  (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ rate/4)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "D" => cirPivotInverseTilt hν (rate := rate) (j : ℝ) false α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr (j : ℝ) false α ha
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false α
local notation "J" => cirMovingRankFlux hν hr (j : ℝ) false α ha hb
local notation "R" => cirMovingStateRank hν hr (j : ℝ) false d α ha hb false
local notation "A" => cirMovingAffineDrift hν hr (j : ℝ) false d
local notation "F" => cirMovingHorizontalCurrent hν hr j false s ξ d α ha hb

private theorem current_ae (u : V) :
    F u =ᵐ[μ] fun z =>
      s.a z.1/2 * (X u z - J (X u) z) + s.ρ z.1 * Real.sqrt (s.a z.1) * ξ * G u z +
        (d.D z.1*(rate*z.2/ν)+d.c z.1*(ν-rate*z.2))*S u z/Real.sqrt (rate*z.2/ν) -
        R (S u) z := by
  let f := s.halfMap μ (X u - J (X u))
  let g := s.crossMap μ ξ (G u)
  filter_upwards [Lp.coeFn_sub (f+g+A u) (R (S u)),Lp.coeFn_add (f+g) (A u),
    Lp.coeFn_add f g,s.halfMap_ae μ (X u - J (X u)),Lp.coeFn_sub (X u) (J (X u)),
    s.crossMap_ae μ ξ (G u),cirMovingAffineDrift_ae hν hr (j : ℝ) false d u]
    with z h₁ h₂ h₃ hf hx hg ht
  change f z = _ at hf
  change g z = _ at hg
  change (f+g+A u-R (S u) : H) z = _
  rw [h₁,Pi.sub_apply,h₂,Pi.add_apply,h₃,Pi.add_apply,hf,hx,Pi.sub_apply,hg,ht]

private theorem current_algebra (a b c t m n q f X₀ Y₀ S₀ J₀ R₀ k kx : ℝ)
    (hJ : t*J₀ = q*kx) (hR : t*R₀ = (b*m+c*n/2)*k/q) :
    t*(a/2*(X₀-J₀)+f*Y₀+(b*m+c*n)*S₀/q-R₀) =
      a/2*(t*X₀-q*kx)+f*(t*Y₀)+((b*m+c*n)*(t*S₀)-(b*m+c*n/2)*k)/q := by
  rw [sub_div,← hR,← hJ]
  ring

theorem cirMovingHorizontalCurrent_inverseTilt
    (hc : ∀ x, d.c x / Real.sqrt (rate/ν) = s.ρ x * Real.sqrt (s.a x) * ξ)
    (a b c : Lp ℝ ⊤ μ)
    (ea : a =ᵐ[μ] fun z => s.a z.1) (eb : b =ᵐ[μ] fun z => d.D z.1)
    (ec : c =ᵐ[μ] fun z => d.c z.1) (u : V) :
    D (F u) = cirLinearizedHorizontalFlux hν hr (j : ℝ) false a b c (T u) := by
  have h₁ := cirMovingRankFlux_inverseTilt_ae hν hr j false α ha hb u
  have h₂ := cirMovingStateRank_inverseTilt_ae hν hr j false α ha d hb u
  have h₃ := cirLinearizedHorizontalFlux_ae hν hr (j : ℝ) false a b c (T u)
  dsimp only at h₃
  rw [cirEnergyGraph_inverseTilt_horizontal hν hr (j : ℝ) false α ha u,
    cirEnergyGraph_inverseTilt_vertical hν hr (j : ℝ) false α ha u,
    cirEnergyGraph_inverseTilt_state hν hr (j : ℝ) false α ha u] at h₃
  have hd := cirPivotInverseTilt_ae hν (rate := rate) (j : ℝ) false α ha
  apply Lp.ext
  filter_upwards [ea,eb,ec,hd (F u),current_ae hν hr j s ξ d α ha hb u,h₃,
    hd (X u),hd (G u),hd (S u),hd (J (X u)),hd (R (S u)),h₁,h₂]
    with z hA hB hC hD hF hL hX hG hS hJ hR hK hP
  rw [hJ] at hK
  rw [hR] at hP
  rw [hD,hF,hL,hA,hB,hC,hc,hX,hG,hS]
  exact current_algebra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK hP

end DufetelleMath.MathematicalFinance
