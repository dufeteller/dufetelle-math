/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalMarginalSpatialForm
import Foundations.Analysis.CollectedScalarPriceForm

/-! The collected scalar price coefficients of the full CIR linearization. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCollectedMarginalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCollectedMarginalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "B" => (Lp ℝ ⊤ w : Type)
local notation "B₂" => (Lp ℝ ⊤ μe : Type)
local notation "K" => cirConstantMarginalGraph hν hr j false
local notation "S" => (cirClosedEnergyMarginal hν hr j false).comp (K).subtypeL
local notation "D" => (cirClosedEnergyMarginalDerivative hν hr j false).comp (K).subtypeL

/-- The factor-constant trial and test restriction of the full CIR form is
exactly the scalar price form used in the marginal inverse. -/
theorem cirFullLinearizedSpatialForm_on_constantMarginals (ξ : ℝ) (a b c L q : B₂)
    (a₀ b₀ c₀ L₀ q₀ : B) (ha : a =ᵐ[μe] fun z => a₀ z.1) (hb : b =ᵐ[μe] fun z => b₀ z.1)
    (hc : c =ᵐ[μe] fun z => c₀ z.1) (hL : L =ᵐ[μe] fun z => L₀ z.1)
    (hq : q =ᵐ[μe] fun z => q₀ z.1) (u v : K) :
    cirFullLinearizedSpatialForm hν hr j ξ a b c L q u.val v.val =
      weightedScalarPriceForm S D ((1/2 : ℝ) • a₀) b₀
        (bochnerScalarMul L₀ ((1/2 : ℝ) • a₀)) (bochnerScalarMul L₀ b₀+q₀) u v := by
  rw [cirFullLinearizedSpatialForm_on_marginal,
    cirLocalSpatialForm_on_constantMarginals hν hr j ξ a b c L q a₀ b₀ c₀ L₀ q₀ ha hb hc hL hq,
    weightedScalarPriceForm_eq_scoredCurrent]
  have hf : cirMarginalScalarFlux hν hr j false a₀ b₀ u =
      bochnerScalarMul ((1/2 : ℝ) • a₀) (D u)+bochnerScalarMul b₀ (S u) := by
    simp only [cirMarginalScalarFlux,ContinuousLinearMap.comp_apply,add_apply,
      smul_apply,map_smul,Submodule.subtypeL_apply]
  rw [hf]
  rfl

end DufetelleMath.MathematicalFinance
