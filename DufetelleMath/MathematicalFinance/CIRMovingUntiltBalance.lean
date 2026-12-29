/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingUntiltForm
import DufetelleMath.MathematicalFinance.CIRMovingTotalEquation

/-! Removing the time tilt recovers the unpenalized local evolution on the total physical state. -/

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
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) false d
local notation "P₀" => cirMovingFrozenPrice hν hr j false s d
local notation "P₁" => cirMovingFrozenValue hν hr j false s
local notation "δ" => Real.sqrt (rate/ν)
local notation "Cov" => (∀ x, d.c x / δ = s.ρ x * Real.sqrt (s.a x) * ξ)

variable {ε : ℝ} (m : CIRMovingIncrementAt ε)
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false
local notation "C[" h "]" => cirMovingReferenceGraph hν hr (j:ℝ) false h
local notation "U₀" => C[show (0:ℝ) ≤ rate/4 by positivity]
local notation "M" => (Lp ℝ ⊤ μe : Type)
local notation "T[" a "," h "]" => cirEnergyGraph_inverseTilt hν hr (j:ℝ) false a h

theorem cirMovingUntilt_unit {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ rate/4) :
    T[α,ha] C[hb] = U₀ := by
  rw [cirMovingReferenceGraph_inverseTilt]
  apply cirClosedEnergyGraph_state_injective hν hr (j:ℝ) false
  apply Lp.ext
  filter_upwards [cirMovingReferenceGraph_state hν hr (j:ℝ) false
      (show α-α ≤ rate/4 by rw [sub_self]; positivity),
    cirMovingReferenceGraph_state hν hr (j:ℝ) false (show (0:ℝ) ≤ rate/4 by positivity)]
    with z h₁ h₂
  rw [h₁,h₂,sub_self]

/-- At each time the derivative of the transformed perturbation and
the local spatial form on the total physical state sum to zero. -/
theorem cirMovingUntilt_balance {t : ℝ} (ha : 0 ≤ R-L*t) (hb : R-L*t ≤ rate/4)
    (hc : Cov) (a b c l : M)
    (h : IsCIRMovingFrozenProfile (ν:=ν) (rate:=rate) j s d m a b c l)
    (x y : V) (w z : V →L[ℝ] ℝ)
    (he : IsCIRMovingFrozenBalance (ξ:=ξ) hν hr j false s d m t hb x w)
    (hy : y = T[R-L*t,ha] x)
    (hz : ∀ v, z v = (w + ((L/2) • P) x) (T[R-L*t,ha] v)) :
    z + cirLocalSpatialForm hν hr ξ (j:ℝ) false a b c l 0 0 (U₀ + y) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hf := cirMovingUntilt_form hν hr j s ξ d (R-L*t) m ha hc a b c l h (C[hb]+x) v
  rw [map_add T[R-L*t,ha],cirMovingUntilt_unit hν hr j ha hb,← hy] at hf
  have hw := he (T[R-L*t,ha] v)
  rw [add_assoc, hf] at hw
  change z v + cirLocalSpatialForm hν hr ξ (j:ℝ) false a b c l 0 0 (U₀+y) v = 0
  rw [hz]
  exact hw

end DufetelleMath.MathematicalFinance
