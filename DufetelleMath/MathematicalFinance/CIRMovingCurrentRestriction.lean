/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingDividedGradient

/-! Local currents and Hardy masses restrict from the heavy graph to
the light graph. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate (j:ℝ) b
local notation "H[" b "]" => (Lp ℝ 2 (μ[b]) : Type)
local notation "S[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 0
local notation "X[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 1
local notation "Y[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 2
local notation "M[" b "]" => cirClosedEnergyGraph_hardyMul hν hr (j:ℝ) b false
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate (μ[b]) : Type)
local notation "Q" => cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top
  (cirMovingWeight_le hν hr (j:ℝ))
local notation "ac" => cirMovingWeight_ac hν hr (j:ℝ)
local notation "co" => cirClosedEnergyGraph_restrictMeasure_component_ae ν rate
  ENNReal.one_ne_top (cirMovingWeight_le hν hr (j:ℝ))

variable (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)
local notation "G[" b "]" => cirMovingClosedVerticalGradient hν hr (j:ℝ) b α
local notation "F[" b "]" => cirMovingLocalCurrent hν hr j b s ξ d α
local notation "T[" b "]" => cirMovingAffineDrift hν hr (j:ℝ) b d

theorem cirMovingMass_restrict (u : V[true]) :
    M[false] (Q u) =ᵐ[μ[false]] M[true] u := by
  filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr (j:ℝ) false false (Q u),
    (ac).ae_le (cirClosedEnergyGraph_hardyMul_ae hν hr (j:ℝ) true false u),co 0 u]
    with z h₀ h₁ h
  rw [h₀,h₁,h]

theorem cirMovingVertical_restrict (u : V[true]) :
    G[false] (Q u) =ᵐ[μ[false]] G[true] u := by
  filter_upwards [cirMovingClosedVerticalGradient_ae hν hr (j:ℝ) false α (Q u),
    (ac).ae_le (cirMovingClosedVerticalGradient_ae hν hr (j:ℝ) true α u),co 2 u,co 0 u]
    with z h₀ h₁ hY hS
  rw [h₀,h₁,hY,hS]

omit [IsLocallyFiniteMeasure (μ[false])] [IsLocallyFiniteMeasure (μ[true])] in
theorem cirMovingLocalCurrent_ae (b : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) b)]
    (u : V[b]) : F[b] u =ᵐ[μ[b]] fun z =>
      s.a z.1/2 * X[b] u z + s.ρ z.1 * Real.sqrt (s.a z.1) * ξ * G[b] u z +
        (d.D z.1*(rate*z.2/ν)+d.c z.1*(ν-rate*z.2))*S[b] u z/Real.sqrt (rate*z.2/ν) := by
  let f := s.halfMap (μ[b]) (X[b] u)
  let g := s.crossMap (μ[b]) ξ (G[b] u)
  filter_upwards [Lp.coeFn_add (f+g) (T[b] u),Lp.coeFn_add f g,s.halfMap_ae (μ[b]) (X[b] u),
    s.crossMap_ae (μ[b]) ξ (G[b] u),cirMovingAffineDrift_ae hν hr (j : ℝ) b d u]
    with z h₂ h₃ hf hg ht
  change f z = _ at hf
  change g z = _ at hg
  change (f+g+T[b] u : H[b]) z = _
  rw [h₂,Pi.add_apply,h₃,Pi.add_apply,hf,hg,ht]

theorem cirMovingLocalCurrent_restrict (u : V[true]) :
    F[false] (Q u) =ᵐ[μ[false]] F[true] u := by
  filter_upwards [cirMovingLocalCurrent_ae hν hr j s ξ d α false (Q u),
    (ac).ae_le (cirMovingLocalCurrent_ae hν hr j s ξ d α true u),
    co 0 u,co 1 u,cirMovingVertical_restrict hν hr j α u] with z h₀ h₁ hS hX hG
  rw [h₀,h₁,hS,hX,hG]

end DufetelleMath.MathematicalFinance
