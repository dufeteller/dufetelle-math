/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetTypes

/-! Selection of the two order-zero diagonal inverses on every band and initial interval. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate ξ T₀ : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)

/-- The variance cutoff is fixed before the choice of derivative order and time horizon. -/
noncomputable def cirCompensatedGaussianHigherPhysicalInverseCap (hb : 1 ≤ b) (hν : 1 < ν)
    (hr : 0 < rate) (hξ : 0 < ξ) : ℝ :=
  (exists_cirCompensatedGaussianUniformPairedBudget hb hν hr hξ).choose

theorem cirCompensatedGaussianHigherPhysicalInverseCap_pos :
    0 < cirCompensatedGaussianHigherPhysicalInverseCap hb hν hr hξ :=
  (exists_cirCompensatedGaussianUniformPairedBudget hb hν hr hξ).choose_spec.1

local notation "G[" j "," T "," w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "Y[" j "," T "," w "]" => cirPhysicalJetDual ν rate j T w
local notation "F[" j "," T "]" => cirPhysicalJetSource ν rate j T true

/-- At each duration and center choose diagonal equivalences witnessing the same two
inverse budgets, with exact weight agreement on all heavy data. -/
theorem exists_cirCompensatedGaussianBandEquivalences (T₀ : ℝ)
    (ha₀ : a ≤ cirCompensatedGaussianHigherPhysicalInverseCap hb hν hr hξ) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ {T : ℝ} (j : ℝ) (hT : 0 ≤ T) (_ : T ≤ T₀)
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)],
      ∃ (e₀ : G[j,T,false] ≃L[ℝ] Y[j,T,false]) (e₁ : G[j,T,true] ≃L[ℝ] Y[j,T,true]),
        e₀.toContinuousLinearMap = cirCompensatedLightDiagonal ha hb hν hr ξ j hT ∧
        e₁.toContinuousLinearMap = cirCompensatedHeavyDiagonal ha hb hν hr ξ j hT ∧
        ‖e₀.symm.toContinuousLinearMap‖ ≤ B₀ ∧ ‖e₁.symm.toContinuousLinearMap‖ ≤ B₁ ∧
        ∀ f : F[j,T],
          let u := cirCompensatedBandSolve ha hb hν hr ξ j hT e₀ e₁ f
          cirPhysicalJetMatches hν hr j u.1 u.2 := by
  have H := @(exists_cirCompensatedGaussianUniformPairedBudget hb hν hr hξ).choose_spec.2 a T₀ ha ha₀
  have h := H.choose_spec.choose_spec.choose_spec
  refine ⟨H.choose_spec.choose,H.choose_spec.choose_spec.choose,h.2.1,h.2.2.1,?_⟩
  intro T j hT hTop hLight hHeavy
  have step := @h.2.2.2 T j hT hTop hLight
    (fun w => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j w)
  have he := step.choose_spec.choose_spec
  refine ⟨step.choose,step.choose_spec.choose,?_,?_,he.2.2.1,he.2.2.2.1,?_⟩
  · exact he.1
  · exact he.2.1
  · exact he.2.2.2.2.2

end DufetelleMath.MathematicalFinance
