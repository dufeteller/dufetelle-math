/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalPairedSolveMap

/-! Physical equations and inverse estimates of the paired linear solve. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPairedEquationsGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPairedEquationsGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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
local notation "U[" b "]" => (Lp V[b] 2 τ : Type)
local notation "W[" b "]" => (Lp (Lp ℝ ⊤ μ[b]) ⊤ τ : Type)
local notation "H[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "F[" b "]" => (Lp (H[b] × H[b]) 2 τ : Type)
local notation "Y[" b "]" => (Lp (V[b] →L[ℝ] ℝ) 2 τ : Type)

/-- The diagonal inverse norm controls the forward graph norm at every state. -/
theorem cirContinuousEquiv_graphEstimate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {B : ℝ}
    (hB : ‖e.symm.toContinuousLinearMap‖ ≤ B) (u : E) : ‖u‖ ≤ B*‖e u‖ := by
  have h := e.symm.toContinuousLinearMap.le_of_opNorm_le hB (e u)
  exact (congrArg norm (e.symm_apply_apply u)).ge.trans h

/-- The paired solution solves the light and heavy equations with their respective physical loads. -/
theorem cirPhysicalPairedSolve_equations (L₀ : W[false]) (a b c L₁ σ₁ : W[true])
    (E₀ : G[false] ≃L[ℝ] Y[false]) (E₁ : G[true] ≃L[ℝ] Y[true]) (F : F[true]) :
    let S := cirPhysicalPairedSolveMap hν hr j L₀ a b c L₁ σ₁ E₀ E₁ F
    E₀ S.1 = cirBochnerTranslatedFluxLoad hν hr j false L₀ 0 (cirBochnerFluxData_restrictHeavy hν hr j F) 0 ∧
      E₁ S.2 = cirBochnerTranslatedFluxLoad hν hr j true L₁ σ₁ F 0+
        cirFullHeavyProjectedBochnerLoad hν hr j a b c L₁ σ₁ S.1.val.1 := by
  intro S
  let f₀ := cirBochnerTranslatedFluxLoad hν hr j false L₀ 0 (cirBochnerFluxData_restrictHeavy hν hr j F) 0
  let g₀ := E₀.symm f₀
  let f₁ := cirBochnerTranslatedFluxLoad hν hr j true L₁ σ₁ F 0+
    cirFullHeavyProjectedBochnerLoad hν hr j a b c L₁ σ₁ g₀.val.1
  have he : S = (g₀,E₁.symm f₁) := cirPhysicalPairedSolveMap_apply hν hr j L₀ a b c L₁ σ₁ E₀ E₁ F
  have h₀ : S.1 = g₀ := congrArg Prod.fst he
  have h₁ : S.2 = E₁.symm f₁ := congrArg Prod.snd he
  refine ⟨(congrArg E₀ h₀).trans (E₀.apply_symm_apply f₀),?_⟩
  exact ((congrArg E₁ h₁).trans (E₁.apply_symm_apply f₁)).trans
    (congrArg (fun g : G[false] => cirBochnerTranslatedFluxLoad hν hr j true L₁ σ₁ F 0+
      cirFullHeavyProjectedBochnerLoad hν hr j a b c L₁ σ₁ g.val.1) h₀.symm)

/-- The sum of the raw and rank dual loads is the load of the sum of their normalized flux pairs. -/
theorem cirFullHeavyProjectedBochnerLoad_add_raw (a b c L σ : W[true]) (f : F[true]) (u : U[false]) :
    let R := cirBochnerHeavyRankFluxPair hν hr j a b c
      ((ContinuousLinearMap.id ℝ V[false]-cirClosedConstantMeanLift hν hr j false).compLpL 2 τ u)
    cirBochnerTranslatedFluxLoad hν hr j true L σ f 0+cirFullHeavyProjectedBochnerLoad hν hr j a b c L σ u =
      cirBochnerTranslatedFluxLoad hν hr j true L σ (f+R) 0 := by
  intro R
  let M := cirBochnerTranslatedFluxLoadMap hν hr j true L σ 0
  change M f+M R = M (f+R)
  exact (map_add M f R).symm

end DufetelleMath.MathematicalFinance
