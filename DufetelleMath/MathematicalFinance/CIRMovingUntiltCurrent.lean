/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCurrentAlgebra
import DufetelleMath.MathematicalFinance.CIRMovingCurrentIncrement
import DufetelleMath.MathematicalFinance.CIRMovingCurrentRestriction
import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm
import DufetelleMath.MathematicalFinance.CIRMovingTiltCoordinates
import DufetelleMath.MathematicalFinance.CIRMovingHorizontalGradient

/-! The inverse exponential takes the frozen current to the ordinary physical horizontal flux. -/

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

def IsCIRMovingFrozenProfile (a b c l : M) : Prop :=
  ∀ᵐ z ∂μe, a z = A[z.1] ∧ b z = B₀[z.1] ∧ c z = C[z.1] ∧ l z = d.score z.1

theorem cirMovingUntilt_current (hc : Cov) (a b c l : M)
    (h : IsCIRMovingFrozenProfile (ν:=ν) (rate:=rate) j s d m a b c l) (u : V) :
    D (F u + I u) = J a b c (T u) := by
  apply Lp.ext
  have he := cirLocalHorizontalFlux_ae hν hr (j:ℝ) false a b c (T u)
  dsimp only at he
  rw [cirEnergyGraph_inverseTilt_state hν hr (j:ℝ) false α ha,
    cirEnergyGraph_inverseTilt_horizontal hν hr (j:ℝ) false α ha,
    cirEnergyGraph_inverseTilt_vertical hν hr (j:ℝ) false α ha] at he
  have hd := cirPivotInverseTilt_ae hν (rate:=rate) (j:ℝ) false α ha
  filter_upwards [h,he,hd (F u + I u),Lp.coeFn_add (F u) (I u),hd (S u),hd (X u),hd (G u),
    cirMovingLocalCurrent_ae hν hr j s ξ d α false u,cirMovingCurrentIncrement_ae hν hr j false s ξ d α m u,
    cirMovingFrozenPrice_ae hν hr j false s d u,cirMovingFrozenValue_ae hν hr j false s u,
    cirEnergyMeasure_ae_factor_pos (rate:=rate) hν (j:ℝ) false] with z hp hz ht hf hs hx hg h₀ h₁ h₂ h₃ hy
  rw [ht,hf,Pi.add_apply,h₁,h₀,h₂,h₃,hz,hp.1,hp.2.1,hp.2.2.1,hx,hg,hs,← hc]
  exact cirMovingCurrent_recombine (div_pos (mul_pos hr hy) (zero_lt_one.trans hν))
    (s.a z.1) (d.D z.1) (d.c z.1) δ (ν-rate*z.2) (X u z) (G u z) (S u z)
    (m.p z.1) (m.q z.1) (deriv m.p z.1) (Real.exp ((-α/2)*z.2))

end DufetelleMath.MathematicalFinance
