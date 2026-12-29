/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightForm
import DufetelleMath.MathematicalFinance.CIRMovingConstantTest

/-! The transformed local equation in a light band is the ordinary physical equation. -/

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

local notation "E" => cirMovingLocalForm hν hr j false s ξ d α
/-- In a light band the frozen equation, tested against the inverse
exponential, has precisely the two physical currents. -/
theorem cirMovingUntilt_form (hc : Cov) (a b c l : M)
    (h : IsCIRMovingFrozenProfile (ν:=ν) (rate:=rate) j s d m a b c l) (u v : V) :
    E u (T v) + ⟪I u,X (T v) + U (T v)⟫_ℝ =
      cirLocalSpatialForm hν hr ξ (j:ℝ) false a b c l 0 0 (T u) v := by
  have hh := cirMovingUntilt_current hν hr j s ξ d α m ha hc a b c l h u
  have hx : X (T v) + U (T v) = D (X v + U v) := by
    rw [map_add,cirEnergyGraph_inverseTilt_horizontal,cirEnergyGraph_inverseTilt_priceCorrection]
  have hl : ∀ᵐ z ∂μe, l z = d.score z.1 := h.mono fun _ hz => hz.2.2.2
  rw [cirMovingLocalForm_apply,cirMovingFactorCorrection_light_zero hν hr j,add_zero,hx,
    cirEnergyGraph_inverseTilt_vertical_test,
    cirMovingLightForm hν hr j ξ d a b c l hl,
    cirEnergyGraph_inverseTilt_vertical,← hh,← cirPivotInverseTilt_symmetric,
    inner_add_left,cirPivotInverseTilt_symmetric hν (j:ℝ) false α ha (G u) (Y v)]
  exact add_right_comm _ _ _

end DufetelleMath.MathematicalFinance
