/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedEvolutionCriterion

/-! Common realization of the three corrections to the physical evolution. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr j false l 0
local notation "Loc" => cirLocalSpatialForm hν hr ξ j false

local notation "J" => cirJointCurrentForm hν hr j
local notation "Y" => cirPerturbedVerticalEnergyForm hν hr j false

local notation "Pair" => cirLocalDivergencePair hν hr j

/-- At each time the same bounded fields work for all price test scores. -/
def HasCIRExtraFieldAt (ε : ℝ) (u : V) (f : H × H) : Prop :=
  ∃ (p q d e p' q' d' e' : B) (z : B × B × B),
    ‖p‖ ≤ ε ∧ ‖q‖ ≤ ε ∧ ‖d‖ ≤ ε ∧ ‖e‖ ≤ ε ∧
    ‖p'‖ ≤ ε ∧ ‖q'‖ ≤ ε ∧ ‖d'‖ ≤ ε ∧ ‖e'‖ ≤ ε ∧ ‖z‖ ≤ ε ∧
    ∀ L : B, R[L] f = (J p q d e L + J p' q' d' e' L + Y z 0) u

theorem hasCIRExtraFieldAt_of_sum {ε : ℝ} (u : V) (f g h v : H × H)
    (hf : f = g + h + v)
    (hg : ∃ p q d e : B, ‖p‖ ≤ ε ∧ ‖q‖ ≤ ε ∧ ‖d‖ ≤ ε ∧ ‖e‖ ≤ ε ∧ g = Pair p q d e u)
    (hh : ∃ p q d e : B, ‖p‖ ≤ ε ∧ ‖q‖ ≤ ε ∧ ‖d‖ ≤ ε ∧ ‖e‖ ≤ ε ∧ h = Pair p q d e u)
    (hv : ∃ z : B × B × B, ‖z‖ ≤ ε ∧ ∀ L : B, R[L] v = Y z 0 u) :
    HasCIRExtraFieldAt hν hr j ε u f := by
  obtain ⟨p,q,d,e,hp,hq,hd,he,hg⟩ := hg
  obtain ⟨p',q',d',e',hp',hq',hd',he',hh⟩ := hh
  obtain ⟨z,hz,hv⟩ := hv
  refine ⟨p,q,d,e,p',q',d',e',z,hp,hq,hd,he,hp',hq',hd',he',hz,fun L => ?_⟩
  rw [hf,map_add,map_add,hv,hg,hh]
  rfl

theorem HasCIRExtraFieldAt.evolution {ε κ β K : ℝ}
    (a b c L r : B) (U u : V) (du : V →L[ℝ] ℝ) (f : H × H)
    (hf : HasCIRExtraFieldAt hν hr j ε (U+u) f)
    (hA : ∀ v : V, κ*‖v‖^2 ≤ Loc a b c L 0 r v v + β*‖S[0] v‖^2)
    (hL : ‖L‖ ≤ K)
    (hε : cirJointCurrentBudget ν rate K*ε + cirJointCurrentBudget ν rate K*ε ≤ κ/2)
    (hz : cirPerturbedVerticalFluxConstant ν rate*ε ≤ κ/2/2)
    (hEq : du + Loc a b c L 0 r (U+u) + R[L] f = 0) :
    HasCIRPerturbedEvolutionAt (ν := ν) (rate := rate) j (κ/2/2) β U u du := by
  obtain ⟨p,q,d,e,p',q',d',e',z,hp,hq,hd,he,hp',hq',hd',he',hZ,hf⟩ := hf
  have hν₀ : 0 ≤ ν := zero_le_one.trans hν.le
  have hC : 0 ≤ cirPerturbedVerticalFluxConstant ν rate := by
    unfold cirPerturbedVerticalFluxConstant
    positivity
  refine hasCIRPerturbedEvolutionAt_of_currents hν hr ξ j a b c L r p q d e p' q' d' e' z U u du
    hA hp hq hd he hp' hq' hd' he' hL hε ((mul_le_mul_of_nonneg_left hZ hC).trans hz) ?_
  rw [hf,add_assoc] at hEq
  rw [add_assoc (Loc a b c L 0 r)]
  exact hEq

end DufetelleMath.MathematicalFinance
