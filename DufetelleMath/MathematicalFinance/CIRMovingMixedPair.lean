/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCovarianceCurrent
import DufetelleMath.MathematicalFinance.CIRMovingCovarianceProduct
import DufetelleMath.MathematicalFinance.CIRMovingMixedPointwise

/-! Exchange of the nonlinear covariance profile in the moving light graph. -/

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

/-- The factor current paired with the price profile p. Its derivative
contains both the derivative of p and the derivative of the market transport. -/
def IsCIRMovingMixedFlux (p q : ℝ → ℝ) (u : V) (g : H) : Prop :=
  g =ᵐ[μe] fun z => d.c z.1 * p z.1 / δ * X u z +
    (d.c z.1 * deriv p z.1 + (deriv d.c z.1 + d.c z.1 * q z.1)*p z.1) *
      Real.sqrt z.2 * S u z

theorem cirMovingMixedPair (ha : 0 ≤ α) (hc : Cov) {p q : ℝ → ℝ} {Q N : ℝ}
    (hp : ContDiff ℝ 1 p) (hq : Continuous q)
    (hl : ∀ x, d.score x = cirPriceBandScore (j:ℝ) x - q x)
    (hQ : ∀ x, |q x| ≤ Q) (hm : ∀ x, |p x| ≤ N ∧ |deriv p x| ≤ N)
    (u : V) (f g : H)
    (hf : f =ᵐ[μe] fun z => p z.1 * (F u z-P₀ u z))
    (hg : IsCIRMovingMixedFlux (ν:=ν) (rate:=rate) j d p q u g)
    (v : V) : ⟪g,Z v⟫_ℝ = ⟪f,X v + U v⟫_ℝ := by
  have hb := cirMovingCovarianceProduct_bound d hp hQ hm
  refine cirMovingMixedExchange_of_ae hν hr (j:ℝ) α ha d u
    (c := fun y => d.c y * p y) (d.smooth_c.mul hp) hq hl hb.choose_spec f g ?_ ?_ v
  · filter_upwards [hf,cirMovingCovarianceCurrent_ae hν hr j s ξ d α hc u,
      Lp.coeFn_sub (F u) (P₀ u)] with z h h₁ h₂
    rw [h₂,Pi.sub_apply] at h₁
    rw [h,h₁]
    ring
  · refine EventuallyEq.trans hg ?_
    exact ae_of_all _ fun z => by
      dsimp only
      rw [cirMovingCovarianceProduct_deriv (q:=q) d hp z.1]

end DufetelleMath.MathematicalFinance
