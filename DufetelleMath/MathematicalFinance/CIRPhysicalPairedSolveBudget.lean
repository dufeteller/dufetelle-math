/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PairedLinearSolveBudget
import DufetelleMath.MathematicalFinance.CIRPhysicalPairedSolveMap
import DufetelleMath.MathematicalFinance.CIRProjectedBochnerLoadBudget
import DufetelleMath.MathematicalFinance.CIRUniformMarginalProjectionNorm

/-! Uniform norm budget of the paired stationary CIR solution map. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPhysicalPairedBudgetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalPairedBudgetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "J[" b "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ[b] 0)
local notation "G[" b "]" => (zeroTraceTimeGraph (μ := τ) J[b] 0 : Type)
local notation "W[" b "]" => (Lp (Lp ℝ ⊤ μ[b]) ⊤ τ : Type)
local notation "H[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "F[" b "]" => (Lp (H[b] × H[b]) 2 τ : Type)
local notation "Y[" b "]" => (Lp (V[b] →L[ℝ] ℝ) 2 τ : Type)
local notation "Yt₀" => Y[false]

/-- The order-zero pair inherits the uniform diagonal inverse budgets from the
raw flux normalizations and the light-state projected rank correction. -/
theorem norm_cirPhysicalPairedSolveMap_le (L₀ : W[false]) (a b c L₁ σ₁ : W[true])
    (E₀ : G[false] ≃L[ℝ] Y[false]) (E₁ : G[true] ≃L[ℝ] Y[true])
    (M : ℝ≥0) (hL₀ : ‖L₀‖ ≤ M) (hL₁ : ‖L₁‖ ≤ M) (hσ₁ : ‖σ₁‖ ≤ M)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M)
    {B₀ B₁ : ℝ} (h₀ : ‖E₀.symm.toContinuousLinearMap‖ ≤ B₀)
    (h₁ : ‖E₁.symm.toContinuousLinearMap‖ ≤ B₁) :
    let L := 2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M
    let R := L*cirRankOneFluxCoefficientBudget ν rate*M*(1+Real.sqrt (1+ν/(ν-1)))
    ‖cirPhysicalPairedSolveMap hν hr j L₀ a b c L₁ σ₁ E₀ E₁‖ ≤
      max (B₀*L) (B₁*(L+R*B₀*L)) := by
  intro L R
  let Q := cirBochnerFluxData_restrictHeavy (T := T) hν hr j
  let P₀ := cirBochnerTranslatedFluxLoadMap hν hr j false L₀ 0 0
  let P₁ := cirBochnerTranslatedFluxLoadMap hν hr j true L₁ σ₁ 0
  let Pᵣ := cirFullHeavyProjectedBochnerLoadMap hν hr j a b c L₁ σ₁
  have hQ : ‖Q‖ ≤ 1 := norm_cirBochnerFluxData_restrictHeavy_le (T := T) hν hr j
  have hP₀ : ‖P₀‖ ≤ L := norm_cirBochnerTranslatedFluxLoadMap_zero_le hν hr j false L₀ 0 M hL₀ (by simp)
  have hP₁ : ‖P₁‖ ≤ L := norm_cirBochnerTranslatedFluxLoadMap_zero_le hν hr j true L₁ σ₁ M hL₁ hσ₁
  have hL : 0 ≤ L := (norm_nonneg P₀).trans hP₀
  let C := ContinuousLinearMap.id ℝ V[false]-cirClosedConstantMeanLift hν hr j false
  have hC : ‖C‖ ≤ 1+Real.sqrt (1+ν/(ν-1)) := norm_cirClosedConstantCenter_light_le hν hr j
  have hRawR := norm_cirFullHeavyProjectedBochnerLoadMap_le hν hr j a b c L₁ σ₁ M hL₁ hσ₁ ha hb hc
  have hCoef : 0 ≤ cirRankOneFluxCoefficientBudget ν rate :=
    (norm_nonneg (cirHeavyRankFluxCoefficientMap hν hr j)).trans (norm_cirHeavyRankFluxCoefficientMap_uniform_le hν hr j)
  have hPᵣ : ‖Pᵣ‖ ≤ R := hRawR.trans (mul_le_mul_of_nonneg_left hC (by positivity))
  let I := (ContinuousLinearMap.fst ℝ (Lp V[false] 2 τ) Yt₀).comp
    (zeroTraceTimeGraph (μ := τ) J[false] 0).subtypeL
  have hI : ‖I‖ ≤ 1 := by
    let fst := ContinuousLinearMap.fst ℝ (Lp V[false] 2 τ) Yt₀
    let incl := (zeroTraceTimeGraph (μ := τ) J[false] 0).subtypeL
    have hf : ‖fst‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ (Lp V[false] 2 τ) Yt₀
    have hi : ‖incl‖ ≤ 1 := Submodule.norm_subtypeL_le _
    exact (fst.opNorm_comp_le incl).trans ((mul_le_mul hf hi (norm_nonneg incl) zero_le_one).trans_eq (one_mul 1))
  have hF : ‖P₀.comp Q‖ ≤ L := (P₀.opNorm_comp_le Q).trans
    ((mul_le_mul hP₀ hQ (norm_nonneg Q) hL).trans_eq (mul_one _))
  have h := norm_pairedLinearSolve_le E₀.symm.toContinuousLinearMap E₁.symm.toContinuousLinearMap
    (P₀.comp Q) P₁ Pᵣ I h₀ h₁ hF hP₁ hPᵣ hI
  have hEq : B₁*(L+R*(B₀*L)) = B₁*(L+R*B₀*L) := by ring
  have hFinal := h.trans_eq (congrArg (max (B₀*L)) hEq)
  exact hFinal

end DufetelleMath.MathematicalFinance
