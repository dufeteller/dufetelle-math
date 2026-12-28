/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRShiftedPivot
import DufetelleMath.MathematicalFinance.CIRJointCurrentGarding
import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalNegativePart

/-! A light pivot criterion including the two joint currents and the vertical correction. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "G" => cirPhysicalJetTimeGraph ν rate j T false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "E" => zeroTraceTimeEnergyEmbedding hT S[0]
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr j false l 0
local notation "Loc" => cirLocalSpatialForm hν hr ξ j false

local notation "Form" => (V →L[ℝ] V →L[ℝ] ℝ)
local notation "J" => cirJointCurrentForm hν hr j
local notation "Y" => cirPerturbedVerticalEnergyForm hν hr j false
local notation "N" => cirEnergyNegativePart j false

/-- At each time only one local form with the specified energy margin
is needed. No time continuity of its coefficient representatives is imposed. -/
def HasCIRPerturbedEvolutionAt (κ β : ℝ) (U u : V) (du : V →L[ℝ] ℝ) : Prop :=
  ∃ A : Form, du + A (U+u) = 0 ∧
    (∀ v : V, κ*‖v‖^2 ≤ A v v + β*‖S[0] v‖^2) ∧
    ∀ v : V, A v (N v) = -A (N v) (N v)

include hν hr in
theorem ae_nonneg_cirPerturbedEvolution_pivotTrace {κ β : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
    (U : V) (g : G) (hOne : ∀ᵐ z ∂μ, S[0] U z = 1)
    (he : ∀ᵐ t ∂τ, HasCIRPerturbedEvolutionAt (ν := ν) (rate := rate) j κ β U (g.val.1 t) (g.val.2 t)) :
    ∀ t : Θ, ∀ᵐ z ∂μ, 0 ≤ 1 + (E g).val.1 t z := by
  let Good := fun t : ℝ => HasCIRPerturbedEvolutionAt (ν := ν) (rate := rate)
    j κ β U (g.val.1 t) (g.val.2 t)
  have ex (t : ℝ) (ht : Good t) : ∃ A : Form, g.val.2 t + A (U+g.val.1 t) = 0 ∧
      (∀ v : V, κ*‖v‖^2 ≤ A v v + β*‖S[0] v‖^2) ∧
      ∀ v : V, A v (N v) = -A (N v) (N v) := ht
  choose! A hx using ex
  refine ae_nonneg_cirShiftedForm_pivotTrace hν hr hT j A hκ (mul_nonneg zero_le_two hβ) U g hOne ?_ ?_ ?_
  · filter_upwards [he] with t ht v
    rw [mul_div_cancel_left₀ β (two_ne_zero : (2 : ℝ) ≠ 0)]
    exact (hx t ht).2.1 v
  · filter_upwards [he] with t ht v
    exact congrArg (fun f : V →L[ℝ] ℝ => f v) (hx t ht).1
  · exact he.mono fun t ht => (hx t ht).2.2

private theorem localAt_add {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A B₀ : X →L[ℝ] X →L[ℝ] ℝ) (u v : X) (hA : A u v = -A v v) (hB : B₀ u v = -B₀ v v) :
    (A + B₀) u v = -(A + B₀) v v := by
  change A u v + B₀ u v = -(A v v + B₀ v v)
  rw [hA,hB,neg_add]

/-- A quarter of the input margin remains after both joint corrections
and the additional vertical factor current. -/
theorem hasCIRPerturbedEvolutionAt_of_currents
    (a b c L r p q d e p' q' d' e' : B) (z : B × B × B) (U u : V) (du : V →L[ℝ] ℝ)
    {κ β ε K : ℝ}
    (hA : ∀ v : V, κ*‖v‖^2 ≤ Loc a b c L 0 r v v + β*‖S[0] v‖^2)
    (hp : ‖p‖ ≤ ε) (hq : ‖q‖ ≤ ε) (hd : ‖d‖ ≤ ε) (he : ‖e‖ ≤ ε)
    (hp' : ‖p'‖ ≤ ε) (hq' : ‖q'‖ ≤ ε) (hd' : ‖d'‖ ≤ ε) (he' : ‖e'‖ ≤ ε)
    (hL : ‖L‖ ≤ K)
    (hε : cirJointCurrentBudget ν rate K*ε + cirJointCurrentBudget ν rate K*ε ≤ κ/2)
    (hz : cirPerturbedVerticalFluxConstant ν rate*‖z‖ ≤ κ/2/2)
    (hEq : du + (Loc a b c L 0 r + (J p q d e L + J p' q' d' e' L) + Y z 0) (U+u) = 0) :
    HasCIRPerturbedEvolutionAt (ν := ν) (rate := rate) j (κ/2/2) β U u du := by
  let A := Loc a b c L 0 r
  let F := J p q d e L
  let G₀ := J p' q' d' e' L
  refine ⟨A+(F+G₀)+Y z 0,hEq,?_,?_⟩
  · have hJ := cirJointCurrentForm_garding hν hr j A p q d e p' q' d' e' L hA
      hp hq hd he hp' hq' hd' he' hL hε
    refine cirPerturbedVerticalEnergyForm_garding hν hr j false (A+(F+G₀)) z 0 hJ ?_
    rwa [norm_zero,mul_zero,add_zero,mul_one]
  · intro v
    have h₀ := cirLocalSpatialForm_negativePart hν hr j false ξ a b c L 0 r v
    have h₁ := cirJointCurrentForm_negativePart hν hr j p q d e L v
    have h₂ := cirJointCurrentForm_negativePart hν hr j p' q' d' e' L v
    have h₃ := cirPerturbedVerticalEnergyForm_negativePart hν hr j false z 0 v
    exact localAt_add _ _ v (N v)
      (localAt_add A _ v (N v) h₀ (localAt_add F G₀ v (N v) h₁ h₂)) h₃

end DufetelleMath.MathematicalFinance
