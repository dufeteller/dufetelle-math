/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullTranslatedBochnerForm
import DufetelleMath.MathematicalFinance.CIRUniformMarginalProjectionNorm
import Foundations.Analysis.BochnerProjectedSpatialFormNorm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Projecting the two spatial forms preserves their finite uniform price-jet budgets. -/

open MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFullJetBudgetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFullJetBudgetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

private theorem iteratedDeriv_clm_comp_real {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : X →L[ℝ] Z) {f : ℝ → X} {d : ℝ} {n : ℕ}
    (h : ContDiffAt ℝ n f d) : iteratedDeriv n (A ∘ f) d = A (iteratedDeriv n f d) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [A.iteratedFDeriv_comp_left h (show (n : ℕ∞ω) ≤ n from le_rfl)]
  rfl

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "W" => (Lp (Lp ℝ ⊤ μe) ⊤ τ : Type)
local notation "S" => (Lp (V →L[ℝ] V →L[ℝ] ℝ) ⊤ τ : Type)
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "C" => ContinuousLinearMap.id ℝ V-P

/-- The uniform jet budgets of the local and complete forms combine with
the fixed gamma projection constants, at all finite price derivative orders. -/
theorem norm_iteratedDeriv_cirFullTranslatedBochnerSpatialForm_le (a b c L q : W) {n : ℕ} {d M₀ M₁ : ℝ}
    (h₀ : ContDiffAt ℝ n (cirBochnerTranslatedSpatialForm hν hr ξ j false false a b c L 0 q) d)
    (h₁ : ContDiffAt ℝ n (cirBochnerTranslatedSpatialForm hν hr ξ j false true a b c L 0 q) d)
    (hM₀ : ‖iteratedDeriv n (cirBochnerTranslatedSpatialForm hν hr ξ j false false a b c L 0 q) d‖ ≤ M₀)
    (hM₁ : ‖iteratedDeriv n (cirBochnerTranslatedSpatialForm hν hr ξ j false true a b c L 0 q) d‖ ≤ M₁) :
    let J := Real.sqrt (1+ν/(ν-1))
    ‖iteratedDeriv n (cirFullTranslatedBochnerSpatialForm hν hr ξ j a b c L q) d‖ ≤ (1+J)*M₁+J*M₀ := by
  intro J
  let A₀ := cirBochnerTranslatedSpatialForm hν hr ξ j false false a b c L 0 q
  let A₁ := cirBochnerTranslatedSpatialForm hν hr ξ j false true a b c L 0 q
  let F₀ : S →L[ℝ] S := bochnerFormPrecompose P
  let F₁ : S →L[ℝ] S := bochnerFormPrecompose C
  have hP : ‖F₀‖ ≤ J := (norm_bochnerFormPrecompose_le P).trans (norm_cirClosedConstantMeanLift_light_le hν hr j)
  have hC : ‖F₁‖ ≤ 1+J := (norm_bochnerFormPrecompose_le C).trans (norm_cirClosedConstantCenter_light_le hν hr j)
  have hA₀ : ContDiffAt ℝ n (F₀ ∘ A₀) d := F₀.contDiff.contDiffAt.comp d h₀
  have hA₁ : ContDiffAt ℝ n (F₁ ∘ A₁) d := F₁.contDiff.contDiffAt.comp d h₁
  have hAdd : iteratedDeriv n ((F₁ ∘ A₁)+(F₀ ∘ A₀)) d =
      F₁ (iteratedDeriv n A₁ d)+F₀ (iteratedDeriv n A₀ d) :=
    (iteratedDeriv_add hA₁ hA₀).trans (congrArg₂ (·+·) (iteratedDeriv_clm_comp_real F₁ h₁)
      (iteratedDeriv_clm_comp_real F₀ h₀))
  change ‖iteratedDeriv n ((F₁ ∘ A₁)+(F₀ ∘ A₀)) d‖ ≤ _
  have h₀' : ‖F₀ (iteratedDeriv n A₀ d)‖ ≤ J*M₀ :=
    (F₀.le_opNorm (iteratedDeriv n A₀ d)).trans (mul_le_mul hP hM₀ (norm_nonneg _) (Real.sqrt_nonneg _))
  have h₁' : ‖F₁ (iteratedDeriv n A₁ d)‖ ≤ (1+J)*M₁ :=
    (F₁.le_opNorm (iteratedDeriv n A₁ d)).trans (mul_le_mul hC hM₁ (norm_nonneg _) (by positivity))
  exact (congrArg norm hAdd).le.trans ((norm_add_le _ _).trans (add_le_add h₁' h₀'))

end DufetelleMath.MathematicalFinance
