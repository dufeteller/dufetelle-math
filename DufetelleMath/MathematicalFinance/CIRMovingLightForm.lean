/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingUntiltCurrent

/-! Expression of the unweighted light equation in terms of the two physical currents. -/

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

variable {ε : ℝ} (m : CIRMovingIncrementAt ε) (ha : 0 ≤ α)
local notation "I" => cirMovingCurrentIncrement hν hr j false s ξ d α m
local notation "D" => cirPivotInverseTilt hν (rate := rate) (j:ℝ) false α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr (j:ℝ) false α ha
local notation "M" => (Lp ℝ ⊤ μe : Type)
local notation "J" => cirLocalHorizontalFlux hν hr (j:ℝ) false
local notation "A[" x "]" => s.a x * (1+m.p x)
local notation "B₀[" x "]" => d.D x * (1+m.p x) + s.a x/2 * deriv m.p x
local notation "C[" x "]" => d.c x * (1+m.q x)

/-- The light-weight unshifted spatial form has zero factor score and no
reaction. Only the price test sees the relative logarithmic derivative. -/
theorem cirMovingLightForm (a b c l : M)
    (hl : ∀ᵐ z ∂μe, l z = d.score z.1) (u v : V) :
    cirLocalSpatialForm hν hr ξ (j:ℝ) false a b c l 0 0 u v =
      ⟪J a b c u, X v + U v⟫_ℝ + ξ^2/2 * ⟪Y u,Y v⟫_ℝ := by
  have he := cirLocalSpatialForm_integral hν hr ξ (j:ℝ) false a b c l 0 0 u v
  dsimp only at he
  have hz := Lp.coeFn_zero ℝ ⊤ μe
  have h₀ : (∫ z, (0 : M) z * S u z * S v z ∂μe) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz] with z h
    simp only [h,Pi.zero_apply,zero_mul]
  rw [he,h₀,add_zero,← real_inner_smul_left]
  refine Eq.trans ?_ (cirEnergyFluxForm_integral (J a b c) ((ξ^2/2) • Y) (X + U) Y u v).symm
  apply integral_congr_ae
  filter_upwards [hz,hl,Lp.coeFn_add (X v) (U v),cirMovingPriceCorrection_ae hν hr (j:ℝ) false d v,
    Lp.coeFn_smul (ξ^2/2) (Y u)] with z hz' h h₁ h₂ h₃
  change _ = J a b c u z * (X v + U v) z + ((ξ^2/2) • Y u) z * Y v z
  rw [h₁,Pi.add_apply,h₂,h,h₃,Pi.smul_apply,smul_eq_mul,hz',Pi.zero_apply,zero_mul,zero_mul,add_zero]

end DufetelleMath.MathematicalFinance
