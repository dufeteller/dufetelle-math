/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterGraph
import DufetelleMath.MathematicalFinance.CIRMovingTestDerivative
import DufetelleMath.MathematicalFinance.CIRInverseTiltStrongContinuity

/-! Exact gradients and strong continuity of the conjugated reference curve. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
open scoped Topology
variable {ν rate a : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "η" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "ν₀" => zero_lt_one.trans hν
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "H" => (Lp E 2 μe : Type)
local notation "Φ" => (fun b y : ℝ => Real.exp (b*y/2))

attribute [local instance] cirFactorMultiplierGraphGroup cirFactorMultiplierGraphSpace
variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe

set_option backward.isDefEq.respectTransparency false
local notation "R[" h "]" => cirMovingReferenceGraph hν hr j heavy h
local notation "G[" b "]" => cirMovingClosedVerticalGradient hν hr j heavy b
local notation "D[" b "," h "]" => cirEnergyGraph_inverseTilt hν hr j heavy b h
local notation "P" => cirMovingTailPotential hν hr j heavy
local notation "J" => hilbertPivotMass (S 0)

theorem cirMovingReferenceGraph_state (ha : a ≤ rate/4) :
    S 0 R[ha] =ᵐ[μe] fun z => Φ a z.2 :=
  cirMovingReferenceGraph_ae hν hr j heavy ha 0

theorem cirMovingReferenceGraph_horizontal (ha : a ≤ rate/4) :
    S 1 R[ha] = 0 := by
  apply Lp.ext
  exact (cirMovingReferenceGraph_ae hν hr j heavy ha 1).trans (Lp.coeFn_zero ℝ 2 μe).symm

theorem cirMovingReferenceGraph_vertical (ha : a ≤ rate/4) :
    G[a] R[ha] = 0 := by
  apply Lp.ext
  filter_upwards [cirMovingClosedVerticalGradient_ae hν hr j heavy a R[ha],
    cirMovingReferenceGraph_state hν hr j heavy ha,
    cirMovingReferenceGraph_ae hν hr j heavy ha 2,Lp.coeFn_zero ℝ 2 μe] with z hG hS hY hz
  change S 2 R[ha] z = a/2 * Φ a z.2 * Real.sqrt z.2 at hY
  rw [hG,hS,hY,hz]
  change _ = (0:ℝ)
  ring

theorem cirMovingReferenceGraph_inverseTilt (ha : a ≤ rate/4) {b : ℝ} (hb : 0 ≤ b) :
    D[b,hb] R[ha] = R[show a-b ≤ rate/4 by linarith] := by
  apply cirClosedEnergyGraph_state_injective hν hr j heavy
  rw [cirEnergyGraph_inverseTilt_state]
  apply Lp.ext
  filter_upwards [cirPivotInverseTilt_ae hν j heavy b hb (S 0 R[ha]),
    cirMovingReferenceGraph_state hν hr j heavy ha,
    cirMovingReferenceGraph_state hν hr j heavy (show a-b ≤ rate/4 by linarith)]
    with z he h₀ h₁
  rw [he,h₀,h₁,← Real.exp_add]
  congr 1
  ring

/-- On nonnegative times the reference is the inverse-tilt orbit starting
from the exponentially conjugated unit state. -/
noncomputable def cirMovingReferenceOrbit (ha : a ≤ rate/4) (L : ℝ) : ℝ → V :=
  (fun s : Ici (0:ℝ) => D[s.val,s.property] R[ha]) ∘
    (fun t : ℝ => (⟨max 0 (L*t),mem_Ici.mpr (le_max_left _ _)⟩ : Ici (0:ℝ)))

theorem continuous_cirMovingReferenceOrbit (ha : a ≤ rate/4) (L : ℝ) :
    Continuous (cirMovingReferenceOrbit hν hr j heavy ha L) := by
  have hc : Continuous (fun t : ℝ => (⟨max 0 (L*t),mem_Ici.mpr (le_max_left _ _)⟩ : Ici (0:ℝ))) :=
    (continuous_const.max (continuous_const.mul continuous_id)).subtype_mk _
  unfold cirMovingReferenceOrbit
  exact Continuous.comp (continuous_cirEnergyGraph_inverseTilt_apply hν hr j heavy R[ha]) hc

theorem cirMovingReferenceOrbit_eq (ha : a ≤ rate/4) {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) :
    cirMovingReferenceOrbit hν hr j heavy ha L t =
      R[show a-L*t ≤ rate/4 from (sub_le_self _ (mul_nonneg hL ht)).trans ha] := by
  change D[max 0 (L*t),le_max_left _ _] R[ha] = _
  rw [cirMovingReferenceGraph_inverseTilt]
  congr 1
  rw [max_eq_right (mul_nonneg hL ht)]

end DufetelleMath.MathematicalFinance
