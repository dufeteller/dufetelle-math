/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyLightEvolutionTests
import DufetelleMath.MathematicalFinance.CIRHeavyLightLocalForm

/-! Transfer and identification of the local CIR evolution across weights. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

namespace DufetelleMath.MathematicalFinance
noncomputable section

open DufetelleMath.Analysis

local instance cirLocalTransferGraphNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

local instance cirLocalTransferGraphNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

/-- A heavy local time solution restricts to a light local time solution
when the coefficients agree in the light measure and the sources agree
on divided interior tests. If the light operator is injective, the
restricted state is the unique light solution. -/
theorem exists_cirLocalEvolution_restrict_heavy {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a₁ D₁ c₁ L₁ σ₁ q₁ : ℝ → Lp ℝ ⊤ (cirEnergyMeasure ν rate j true))
    (a₀ D₀ c₀ L₀ q₀ : ℝ → Lp ℝ ⊤ (cirEnergyMeasure ν rate j false)) :
    let μ := volume.restrict (Ioc 0 T)
    let μ₁ := cirEnergyMeasure ν rate j true
    let μ₀ := cirEnergyMeasure ν rate j false
    let h : μ₀ ≤ (1 : ℝ≥0∞) • μ₁ := by
      dsimp only [μ₀, μ₁]
      rw [cirLightEnergyMeasure_eq_prod, one_smul]
      exact cirLightMeasure_le hν hr j true
    let Q := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top h
    let J := hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ₀ 0)
    let K := hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ₁ 0)
    let A₀ (t : ℝ) := cirLocalSpatialForm hν hr ξ j false (a₀ t) (D₀ t) (c₀ t) (L₀ t) 0 (q₀ t)
    let A₁ (t : ℝ) := cirLocalSpatialForm hν hr ξ j true (a₁ t) (D₁ t) (c₁ t) (L₁ t) (σ₁ t) (q₁ t)
    ∀ (hA₀ : AEStronglyMeasurable A₀ μ) (hA₁ : AEStronglyMeasurable A₁ μ)
      (C₀ C₁ : ℝ≥0) (hC₀ : ∀ᵐ t ∂μ, ‖A₀ t‖ ≤ C₀) (hC₁ : ∀ᵐ t ∂μ, ‖A₁ t‖ ≤ C₁)
      (G₁ : zeroTraceTimeGraph (μ := μ) K 0)
      (F₁ : Lp (cirClosedEnergyGraph ν rate μ₁ →L[ℝ] ℝ) 2 μ)
      (F₀ : Lp (cirClosedEnergyGraph ν rate μ₀ →L[ℝ] ℝ) 2 μ),
      zeroTraceEvolutionOperator K A₁ hA₁ C₁ hC₁ G₁ = F₁ →
      (∀ᵐ t ∂μ, (a₁ t =ᵐ[μ₀] a₀ t) ∧ (D₁ t =ᵐ[μ₀] D₀ t) ∧ (c₁ t =ᵐ[μ₀] c₀ t) ∧
        (L₁ t =ᵐ[μ₀] L₀ t) ∧ (q₁ t =ᵐ[μ₀] q₀ t) ∧ (σ₁ t =ᵐ[μ₁] fun z => (1+z.2)⁻¹)) →
      (∀ v : cirInteriorTests, ∀ᵐ t ∂μ, F₀ t (cirInteriorTestOnGraph ν rate μ₀ v) =
        F₁ t (cirInteriorTestOnGraph ν rate μ₁ (cirHeavyDividedInteriorTest v))) →
      ∃ G₀ : zeroTraceTimeGraph (μ := μ) J 0,
        zeroTraceEvolutionOperator J A₀ hA₀ C₀ hC₀ G₀ = F₀ ∧
        G₀.val.1 = Q.compLpL 2 μ G₁.val.1 ∧
        (Function.Injective (zeroTraceEvolutionOperator J A₀ hA₀ C₀ hC₀) →
          ∀ G : zeroTraceTimeGraph (μ := μ) J 0,
          zeroTraceEvolutionOperator J A₀ hA₀ C₀ hC₀ G = F₀ → G = G₀) := by
  intro μ μ₁ μ₀ h Q J K A₀ A₁ hA₀ hA₁ C₀ C₁ hC₀ hC₁ G₁ F₁ F₀ hG₁ hCoef hSrc
  have hForm (v : cirInteriorTests) : ∀ᵐ t ∂μ, ∀ u : cirClosedEnergyGraph ν rate μ₁,
      A₀ t (Q u) (cirInteriorTestOnGraph ν rate μ₀ v) =
        A₁ t u (cirInteriorTestOnGraph ν rate μ₁ (cirHeavyDividedInteriorTest v)) := by
    filter_upwards [hCoef] with t ht
    obtain ⟨ha,hD,hc,hL,hq,hσ⟩ := ht
    intro u
    exact (cirLocalSpatialForm_heavy_light_pairing hν hr ξ j
      (a₁ t) (D₁ t) (c₁ t) (L₁ t) (σ₁ t) (q₁ t)
      (a₀ t) (D₀ t) (c₀ t) (L₀ t) (q₀ t) ha hD hc hL hq hσ u v).symm
  have hExist : ∃ G₀ : zeroTraceTimeGraph (μ := μ) J 0,
      zeroTraceEvolutionOperator J A₀ hA₀ C₀ hC₀ G₀ = F₀ ∧ G₀.val.1 = Q.compLpL 2 μ G₁.val.1 :=
    exists_cirEvolution_restrict_heavy_of_spatial_tests hν hr j A₀ A₁ hA₀ hA₁ C₀ C₁ hC₀ hC₁
      G₁ F₀ F₁ hG₁ hForm hSrc
  let G₀ := hExist.choose
  have hOp := hExist.choose_spec.1
  have hValue := hExist.choose_spec.2
  exact ⟨G₀,hOp,hValue,fun hInj G hG => hInj (hG.trans hOp.symm)⟩

end

end DufetelleMath.MathematicalFinance
