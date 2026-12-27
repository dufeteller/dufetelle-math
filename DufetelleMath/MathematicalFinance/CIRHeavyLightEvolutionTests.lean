/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRDenseInteriorTestSequence
import DufetelleMath.MathematicalFinance.CIRHeavyLightMassTransfer
import Foundations.Analysis.EvolutionDenseTestTransfer

/-! Transferring CIR time solutions through compact divided tests. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTransferGraphNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTransferGraphNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μt" => volume.restrict (Ioc 0 T)
local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "V₁" => (cirClosedEnergyGraph ν rate μ₁ : Type)
local notation "J₀" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ₀ 0)
local notation "J₁" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ₁ 0)
local notation "test₀" => cirInteriorTestOnGraph ν rate μ₀
local notation "test₁" => cirInteriorTestOnGraph ν rate μ₁

omit [IsLocallyFiniteMeasure μ₀] [IsLocallyFiniteMeasure μ₁] in
include hν hr in
private theorem cirHeavyLightEnergyBound : μ₀ ≤ (1 : ℝ≥0∞) • μ₁ := by
  rw [cirLightEnergyMeasure_eq_prod, one_smul]
  exact cirLightMeasure_le hν hr j true

local notation "Q" => cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top
  (cirHeavyLightEnergyBound hν hr j)

/-- A heavy CIR solution restricts to the light equation when both equations
agree on compact interior tests after division by the heavy weight. -/
theorem exists_cirEvolution_restrict_heavy_of_spatial_tests
    (A₀ : ℝ → V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (A₁ : ℝ → V₁ →L[ℝ] V₁ →L[ℝ] ℝ)
    (hA₀ : AEStronglyMeasurable A₀ μt) (hA₁ : AEStronglyMeasurable A₁ μt)
    (C₀ C₁ : ℝ≥0) (hC₀ : ∀ᵐ t ∂μt, ‖A₀ t‖ ≤ C₀) (hC₁ : ∀ᵐ t ∂μt, ‖A₁ t‖ ≤ C₁)
    (G₁ : zeroTraceTimeGraph (μ := μt) J₁ 0)
    (F₀ : Lp (V₀ →L[ℝ] ℝ) 2 μt) (F₁ : Lp (V₁ →L[ℝ] ℝ) 2 μt)
    (hG₁ : zeroTraceEvolutionOperator J₁ A₁ hA₁ C₁ hC₁ G₁ = F₁)
    (hForm : ∀ v : cirInteriorTests, ∀ᵐ t ∂μt, ∀ u : V₁,
      A₀ t (Q u) (test₀ v) = A₁ t u (test₁ (cirHeavyDividedInteriorTest v)))
    (hSrc : ∀ v : cirInteriorTests, ∀ᵐ t ∂μt,
      F₀ t (test₀ v) = F₁ t (test₁ (cirHeavyDividedInteriorTest v))) :
    ∃ G₀ : zeroTraceTimeGraph (μ := μt) J₀ 0,
      zeroTraceEvolutionOperator J₀ A₀ hA₀ C₀ hC₀ G₀ = F₀ ∧
      G₀.val.1 = (Q).compLpL 2 μt G₁.val.1 := by
  have hDense : ∃ v : ℕ → cirInteriorTests, DenseRange (fun n => test₀ (v n)) :=
    exists_dense_cirInteriorTest_sequence ν rate μ₀
  let v := hDense.choose
  have hv : DenseRange (fun n => test₀ (v n)) := hDense.choose_spec
  let v₀ (n : ℕ) : V₀ := test₀ (v n)
  let v₁ (n : ℕ) : V₁ := test₁ (cirHeavyDividedInteriorTest (v n))
  have hM (n : ℕ) (u : V₁) : J₀ (Q u) (v₀ n) = J₁ u (v₁ n) :=
    (cirHeavyPivotMass_dividedTest hν hr j u (v n)).symm
  let N₀ : NormedAddCommGroup V₀ := (cirClosedEnergyGraph ν rate μ₀).normedAddCommGroup
  let N₁ : NormedAddCommGroup V₁ := (cirClosedEnergyGraph ν rate μ₁).normedAddCommGroup
  let M₀ : @NormedSpace ℝ V₀ _ N₀.toSeminormedAddCommGroup := (cirClosedEnergyGraph ν rate μ₀).normedSpace
  let M₁ : @NormedSpace ℝ V₁ _ N₁.toSeminormedAddCommGroup := (cirClosedEnergyGraph ν rate μ₁).normedSpace
  exact @exists_zeroTraceEvolutionOperator_of_transferred_tests V₀ V₁ N₀ M₀ N₁ M₁ T
    Q J₀ J₁ A₀ A₁ hA₀ hA₁ C₀ C₁ hC₀ hC₁ G₁ F₀ F₁ hG₁ v₀ v₁ hv hM
      (fun n => hForm (v n)) (fun n => hSrc (v n))

end

end DufetelleMath.MathematicalFinance
