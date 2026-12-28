/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightInverseFromPricePathBlocks
import DufetelleMath.MathematicalFinance.CIRLightComplementaryGraphNorms
import DufetelleMath.MathematicalFinance.CIRFullLightOperatorNorm
import Foundations.Analysis.TriangularEvolutionUniformBudget

/-! The centered physical diagonal inverse from continuous price coefficient paths. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPhysicalLightBudgetInverseGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalLightBudgetInverseGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K₀" => cirConstantMarginalGraph hν hr j false
local notation "K₁" => cirCenteredGraphSubmodule hν hr j false
local notation "V₀" => (K₀ : Type)
local notation "V₁" => (K₁ : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "J₀" => cirScalarMarginalMass hν hr j
local notation "J₁" => cirCenteredGraphMass hν hr j false
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Y₀" => (V₀ →L[ℝ] ℝ)
local notation "Y₁" => (V₁ →L[ℝ] ℝ)
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "S₀" => (cirClosedEnergyMarginal hν hr j false).comp (K₀).subtypeL
local notation "D₀" => (cirClosedEnergyMarginalDerivative hν hr j false).comp (K₀).subtypeL

noncomputable local instance cirPhysicalLightBudgetInverseScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirPhysicalLightBudgetInverseScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirPhysicalLightBudgetInverseScalarFormGroup : NormedAddCommGroup (V₀ →L[ℝ] Y₀) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local notation "G₀" => (zeroTraceTimeGraph (μ := τ) J₀ 0 : Type)
local notation "G₁" => (zeroTraceTimeGraph (μ := τ) J₁ 0 : Type)
local notation "F" => (Lp Y 2 τ : Type)
local notation "F₀" => (Lp Y₀ 2 τ : Type)
local notation "F₁" => (Lp Y₁ 2 τ : Type)

/-- The full light inverse on the physical price path inherits a common
budget from its scalar and centered inverses and the two spatial forms. -/
theorem exists_cirFullLightEvolutionEquiv_with_pricePathBudget (hT : 0 ≤ T) (a b c L q : C(Θ,B₀))
    (E₀ : G₀ ≃L[ℝ] F₀) (E₁ : G₁ ≃L[ℝ] F₁) {Bs Bc M₀ M₁ : ℝ}
    (hBs : ‖E₀.symm.toContinuousLinearMap‖ ≤ Bs) (hBc : ‖E₁.symm.toContinuousLinearMap‖ ≤ Bc) :
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    let A₀ := cirScalarMarginalEvolution hν hr j hT (cirCollectedScalarPricePath j a b L q)
    let A₁ := cirCenteredTranslatedBochnerForm hν hr ξ j false (lift a) (lift b) (lift c) (lift L) 0 (lift q) 0
    let A := cirFullLightEvolution hν hr ξ j (lift a) (lift b) (lift c) (lift L) (lift q)
    let d := Real.sqrt (1+ν/(ν-1))
    let C₀ := 2+2*d
    let M := 1+((1+d)*M₁+d*M₀)
    E₀.toContinuousLinearMap = A₀ → E₁.toContinuousLinearMap = zeroTraceEvolutionOfClass J₁ A₁ →
    ‖cirBochnerTranslatedSpatialForm hν hr ξ j false false (lift a) (lift b) (lift c) (lift L) 0 (lift q) 0‖ ≤ M₀ →
    ‖cirBochnerTranslatedSpatialForm hν hr ξ j false true (lift a) (lift b) (lift c) (lift L) 0 (lift q) 0‖ ≤ M₁ →
    ∃ E : G ≃L[ℝ] F, E.toContinuousLinearMap = A ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ C₀*max Bs (Bc*(1+M*C₀*Bs)) := by
  intro lift A₀ A₁ A d C₀ M hA₀ hA₁ hM₀ hM₁
  let r := cirLightMarginalSourceRestriction hν hr j
  let P₀ := zeroTraceTimeGraphMap (μ := τ) J J₀ 0 (cirConstantMarginalProjection hν hr j false)
    r (cirLightMarginalMass_projection hν hr j)
  let L₁ := (cirLightCenteredSourceLift hν hr j).compLpL 2 τ
  let I₁ := cirLightCenteredEvolutionGraphLift (T := T) hν hr j
  let U := cirLightTimeGraphScalarCenteredEquiv (T := T) hν hr j
  let W₀ := cirLightSourceScalarCenteredEquiv (T := T) hν hr j
  have p₀ : (r.compLpL 2 τ).comp A = A₀.comp P₀ :=
    cirFullLightEvolution_project_of_pricePaths hν hr ξ j hT a b c L q
  have p₁ : A.comp I₁ = L₁.comp (zeroTraceEvolutionOfClass J₁ A₁) :=
    cirFullLightEvolution_section_of_pricePaths hν hr ξ j hT a b c L q
  have hB (x : G) : (W₀ (A x)).1 = E₀ (U x).1 := by
    calc
      _ = (r.compLpL 2 τ) (A x) := cirLightSourceScalarCenteredEquiv_marginal hν hr j (A x)
      _ = A₀ (P₀ x) := DFunLike.congr_fun p₀ x
      _ = E₀ (P₀ x) := DFunLike.congr_fun hA₀.symm (P₀ x)
      _ = _ := congrArg E₀ (cirLightTimeGraphScalarCenteredEquiv_marginal hν hr j x).symm
  have hD (x : G₁) : (W₀ (A (U.symm (0,x)))).2 = E₁ x := by
    have he := cirLightTimeGraphScalarCenteredEquiv_centered_section hν hr j x
    have h₁x : A (I₁ x) = L₁ (E₁ x) :=
      (DFunLike.congr_fun p₁ x).trans (congrArg L₁ (DFunLike.congr_fun hA₁.symm x))
    exact (congrArg (fun y : G => (W₀ (A y)).2) he).trans
      ((congrArg (fun y : F => (W₀ y).2) h₁x).trans (cirLightSourceScalarCenteredEquiv_centered_section hν hr j (E₁ x)))
  have hU : ‖U.symm.toContinuousLinearMap‖ ≤ C₀ := norm_cirLightTimeGraphScalarCenteredEquiv_symm_le hν hr j
  have hF : ‖W₀.toContinuousLinearMap‖ ≤ 1 := norm_cirLightSourceScalarCenteredEquiv_le hν hr j
  have hM : ‖A‖ ≤ M := norm_cirFullLightEvolution_le hν hr ξ j (lift a) (lift b) (lift c) (lift L) (lift q) hM₀ hM₁
  have h := exists_splitEvolutionEquiv_with_uniform_budget U W₀ A E₀ E₁ hB hD hBs hBc hU hF hM
  exact h.imp fun E he => ⟨he.1,by simpa only [one_mul,mul_one] using he.2⟩

end DufetelleMath.MathematicalFinance
