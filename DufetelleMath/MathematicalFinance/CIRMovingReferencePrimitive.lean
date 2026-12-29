/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingReferenceOrbit

/-! A primitive formula in the energy dual for the reference curve. -/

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

open InnerProductSpace
variable (ha : a ≤ rate/4) {L T : ℝ}
local notation "p" => cirMovingReferenceOrbit hν hr j heavy ha L
local notation "w" => (fun t => (-L/2) • P (p t))

theorem hasDerivAt_cirMovingReferencePair (hL : 0 < L) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (v : V) :
    HasDerivAt (fun s => J (p s) v) (w t v) t := by
  have he (s : ℝ) : J (p s) v = inner ℝ (S 0 v) (S 0 (p s)) := by
    rw [hilbertPivotMass_apply,real_inner_comm]
  have hw : w t v = -L/2 * P v (p t) :=
    congrArg (-L/2 * ·) (real_inner_comm
      (cirClosedEnergyGraph_hardyMul hν hr j heavy false v)
      (cirClosedEnergyGraph_hardyMul hν hr j heavy false (p t)))
  simp_rw [he,hw]
  refine hasDerivAt_cirMovingPivotTest hν hr j heavy (R := 0) (L := -L) ht v R[ha] p
    (by simpa using mul_pos hL ht.1) ?_
  intro s hs
  have h := mul_nonneg hL.le hs.1
  have eh : 0 - -L*s = L*s := by ring
  refine ⟨eh.symm ▸ h,?_⟩
  change D[max 0 (L*s),le_max_left _ _] R[ha] = _
  congr 2
  exact (max_eq_right h).trans eh.symm

/-- The dual derivative of the moving reference cancels the tail potential
on every initial interval, including the initial trace. -/
theorem cirMovingReferenceOrbit_primitive (hL : 0 < L) (hT : 0 ≤ T) :
    J (p T - p 0) = ∫ s in (0:ℝ)..T, w s := by
  have hc := continuous_cirMovingReferenceOrbit hν hr j heavy ha L
  have hw : Continuous w := (continuous_const (y := -L/2)).smul ((P).continuous.comp hc)
  ext v : 1
  let e : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hj : Continuous (fun t => J (p t) v) := e.continuous.comp ((J).continuous.comp hc)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hj.continuousOn
    (fun t ht => hasDerivAt_cirMovingReferencePair hν hr j heavy ha hL ht v)
    ((e.continuous.comp hw).intervalIntegrable 0 T)
  rw [map_sub]
  exact he.symm.trans (e.intervalIntegral_comp_comm (hw.intervalIntegrable 0 T))

end DufetelleMath.MathematicalFinance
