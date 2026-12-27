/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformMarginalProjectionNorm
import Foundations.Analysis.BochnerProjectedSpatialFormNorm
import DufetelleMath.MathematicalFinance.CIRLightEvolutionDiagonal
import Foundations.Analysis.ZeroTraceSpatialClassNorm

/-! A common norm budget for the complete light CIR time operator. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFullLightBudgetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFullLightBudgetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "W" => (Lp (Lp ℝ ⊤ μe) ⊤ τ : Type)
local notation "S" => (Lp (V →L[ℝ] V →L[ℝ] ℝ) ⊤ τ : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "C" => ContinuousLinearMap.id ℝ V-P

/-- The complete light form inherits the two uniform spatial budgets,
with the explicit costs of the marginal and centered projections. -/
theorem norm_cirFullLinearizedBochnerSpatialForm_le (a b c L q : W)
    {K₀ K₁ : ℝ}
    (h₀ : ‖cirBochnerTranslatedSpatialForm hν hr ξ j false false a b c L 0 q 0‖ ≤ K₀)
    (h₁ : ‖cirBochnerTranslatedSpatialForm hν hr ξ j false true a b c L 0 q 0‖ ≤ K₁) :
    let d := Real.sqrt (1+ν/(ν-1))
    ‖cirFullLinearizedBochnerSpatialForm hν hr ξ j a b c L q‖ ≤ (1+d)*K₁+d*K₀ := by
  intro d
  let A₀ := cirBochnerTranslatedSpatialForm hν hr ξ j false false a b c L 0 q 0
  let A₁ := cirBochnerTranslatedSpatialForm hν hr ξ j false true a b c L 0 q 0
  let F₀ : S →L[ℝ] S := bochnerFormPrecompose P
  let F₁ : S →L[ℝ] S := bochnerFormPrecompose C
  have hP : ‖F₀‖ ≤ d := (norm_bochnerFormPrecompose_le P).trans (norm_cirClosedConstantMeanLift_light_le hν hr j)
  have hC : ‖F₁‖ ≤ 1+d := (norm_bochnerFormPrecompose_le C).trans (norm_cirClosedConstantCenter_light_le hν hr j)
  change ‖F₁ A₁+F₀ A₀‖ ≤ _
  exact (norm_add_le _ _).trans (add_le_add
    ((F₁.le_opNorm A₁).trans (mul_le_mul hC h₁ (norm_nonneg _) (by positivity)))
    ((F₀.le_opNorm A₀).trans (mul_le_mul hP h₀ (norm_nonneg _) (Real.sqrt_nonneg _))))

/-- The dual time derivative adds only one to the full spatial form budget. -/
theorem norm_cirFullLightEvolution_le (a b c L q : W)
    {K₀ K₁ : ℝ}
    (h₀ : ‖cirBochnerTranslatedSpatialForm hν hr ξ j false false a b c L 0 q 0‖ ≤ K₀)
    (h₁ : ‖cirBochnerTranslatedSpatialForm hν hr ξ j false true a b c L 0 q 0‖ ≤ K₁) :
    let d := Real.sqrt (1+ν/(ν-1))
    ‖cirFullLightEvolution hν hr ξ j a b c L q‖ ≤ 1+((1+d)*K₁+d*K₀) := by
  intro d
  let A := cirFullLinearizedBochnerSpatialForm hν hr ξ j a b c L q
  have hA := norm_zeroTraceEvolutionOfClass_le J A
  have hB := norm_cirFullLinearizedBochnerSpatialForm_le hν hr ξ j a b c L q h₀ h₁
  exact hA.trans (add_le_add le_rfl hB)

end DufetelleMath.MathematicalFinance
