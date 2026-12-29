/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.L2PrescribedFlow
import DufetelleMath.MathematicalFinance.CIRHistoryGenerator

/-! Generator histories on changing finite references. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory DufetelleMath.MeasureTheory
variable {ν rate T ξ : ℝ} {A C : ℝ → ℝ → ℝ}
local notation "Θ" => Icc (0:ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "ev" => (fun w : Traj => (w : Ω))
local notation "start[" h "]" => (⟨0,le_rfl,h⟩ : Θ)
variable {μ : Measure (ℝ × ℝ)}
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Pos[" v "]" => (∀ᵐ z ∂μ, 0 ≤ (v) z)
local notation "D[" Q "," t "," v "]" => ((Q) (t)).withDensity (fun z => ENNReal.ofReal ((v) z))
local notation "π[" h "," t "]" => clampTimeInterval h t

/-- Weak generator identity for one homogeneous step with nonnegative
input. Both references may be finite measures distinct from probabilities. -/
def IsCIRMovingGeneratorStep (hT : 0 ≤ T) (ν rate ξ : ℝ) (A C : ℝ → ℝ → ℝ)
    (Q : Θ → Measure State) (F : Θ → Θ → Op) (s t : Θ) (v : H) : Prop :=
  ∀ φ : State → ℝ, IsCIRGeneratorTest φ →
    let b := fun u => ∫ z, cirPhysicalSpatialGenerator ν rate ξ (A (s.val+u))
      (C (s.val+u)) φ z ∂D[Q,π[hT,s.val+u],F s (π[hT,s.val+u]) v]
    IntegrableOn b (Ioc 0 (t.val-s.val)) ∧
      (∫ z, φ z ∂D[Q,t,F s t v]) - (∫ z, φ z ∂D[Q,s,v]) =
        ∫ u in Ioc 0 (t.val-s.val), b u

/-- Linear evolution on a fixed pivot with date-dependent finite references. -/
structure IsCIRMovingPricingEvolution (hT : 0 ≤ T) (ν rate ξ : ℝ)
    (A C : ℝ → ℝ → ℝ) (Q : Θ → Measure State) (F : Θ → Θ → Op) : Prop where
  positive : ∀ s t, s ≤ t → ∀ v : H, Pos[v] → Pos[F s t v]
  diagonal : ∀ s, F s s = ContinuousLinearMap.id ℝ H
  compose : ∀ s t r, s ≤ t → t ≤ r → (F t r).comp (F s t) = F s r
  mass : ∀ s t, s ≤ t → ∀ v : H, (∫ z, F s t v z ∂Q t) = ∫ z, v z ∂Q s
  generator : ∀ s t, s ≤ t → ∀ v : H, Pos[v] →
    IsCIRMovingGeneratorStep hT ν rate ξ A C Q F s t v

variable {hT : 0 ≤ T} {Q m : Icc (0:ℝ) T → Measure (ℝ × ℝ)}
    {F : Icc (0:ℝ) T → Icc (0:ℝ) T → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

/-- A finite history selects a single positive trace. The generator test
on that trace gives the required identity on the event, including its endpoint. -/
theorem IsCIRMovingPricingEvolution.history
    (h : IsCIRMovingPricingEvolution hT ν rate ξ A C Q F)
    (hac : ∀ t, Q t ≪ μ)
    (hm : ∀ t, ∃ v : H, Pos[v] ∧ m t = D[Q,t,v])
    {K : Θ → Θ → Kernel State State} (hk : IsL2KernelFlow Q F K)
    (hc : IsConsistentTransitionFamily m K) {P : Measure Ω} (hl : HasTransitionLaw m K P) :
    HasCIRHistoryGenerator ν rate ξ hT A C P := by
  intro B hB I s t hs hst φ hφ R b
  obtain ⟨v,hv,he,ht⟩ := hk.prescribed_history hac hc hm h.positive hl B hB I s hs
  have hh := h.generator s t hst v hv φ hφ
  let d := fun u => ∫ z, cirPhysicalSpatialGenerator ν rate ξ (A (s.val+u))
    (C (s.val+u)) φ z ∂D[Q,π[hT,s.val+u],F s (π[hT,s.val+u]) v]
  have hd : b =ᵐ[volume.restrict (Ioc 0 (t.val-s.val))] d := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t.val-s.val))] with u hu
    have hu' : s.val+u ∈ Icc 0 T := ⟨add_nonneg s.property.1 hu.1.le,
      (le_sub_iff_add_le'.mp hu.2).trans t.property.2⟩
    have hs' : s ≤ π[hT,s.val+u] := by
      rw [clampTimeInterval_apply_of_mem hT hu']
      exact le_add_of_nonneg_right hu.1.le
    unfold b R d
    rw [ht _ hs']
  refine ⟨hh.1.congr hd.symm,?_⟩
  unfold R
  rw [ht _ hst,he,integral_congr_ae hd]
  exact hh.2

end DufetelleMath.MathematicalFinance
