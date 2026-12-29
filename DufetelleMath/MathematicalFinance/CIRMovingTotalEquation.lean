/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenPositivity
import DufetelleMath.MathematicalFinance.CIRMovingReferencePrimitive

/-! Cancellation of the time potential for the conjugated reference in the total equation. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
set_option backward.isDefEq.respectTransparency false
variable {ν rate T a₀ a₁ r B ξ ε : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (hT : 0 ≤ T) (j : ℤ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "J" => hilbertPivotMass S
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ

open InnerProductSpace
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "Θ" => Icc (0:ℝ) T
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) heavy
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "A[" s "," d "," t "," v "]" => cirMovingFrozenForm hν hr j heavy s ξ d (R-L*t) v
local notation "C[" h "]" => cirMovingReferenceGraph hν hr (j:ℝ) heavy h
local notation "p[" h "]" => cirMovingReferenceOrbit hν hr (j:ℝ) heavy h L
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0

variable (s : CIRMovingSurfaceAt a₀ a₁ r) (d : CIRMovingDriftAt B) (v : CIRMovingIncrementAt ε)
local notation "U" => cirMovingPriceCorrection hν hr (j:ℝ) heavy d
local notation "E[" t "]" => cirMovingLocalForm hν hr j heavy s ξ d (R-L*t)
local notation "I[" t "]" => cirMovingCurrentIncrement hν hr j heavy s ξ d (R-L*t) v

/-- Weak equation after freezing the two profiles. The potential acts on
the perturbation alone, while the two currents see the total state. -/
def IsCIRMovingFrozenBalance (t : ℝ) (hb : R-L*t ≤ rate/4) (x : V) (w : V →L[ℝ] ℝ) : Prop :=
  ∀ z : V, w z + (L/2)*P x z + E[t] (C[hb]+x) z + ⟪I[t] (C[hb]+x),X z + U z⟫_ℝ = 0

theorem cirMovingFrozenBalance_homogeneous {t : ℝ} (ht : 0 ≤ t)
    (ha : R ≤ rate/4) (hb : R-L*t ≤ rate/4) (x : V) (w : V →L[ℝ] ℝ)
    (h : IsCIRMovingFrozenBalance (ξ := ξ) hν hr j heavy s d v t hb x w) (z : V) :
    ((-L/2) • P (p[ha] t) + w) z + A[s,d,t,v] (p[ha] t+x) z = 0 := by
  have hL : 0 < L := (cirMovingCommonSpeed_bounds hν hr).1
  rw [cirMovingReferenceOrbit_eq hν hr (j:ℝ) heavy ha hL.le ht,
    cirMovingFrozenForm_apply]
  have e : P (C[hb]+x) z = P C[hb] z + P x z := by rw [map_add]; rfl
  change -L/2 * P C[hb] z + w z + (E[t] (C[hb]+x) z + L/2 * P (C[hb]+x) z +
    ⟪I[t] (C[hb]+x),X z + U z⟫_ℝ) = 0
  rw [e]
  linarith only [h z]

end DufetelleMath.MathematicalFinance
