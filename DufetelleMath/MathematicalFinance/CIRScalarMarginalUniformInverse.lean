/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarMarginalSpatialPathNorm
import Foundations.Analysis.UniformGardingEstimate

/-! Uniform inverse bounds for the scalar marginal CIR equation. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6250000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirScalarUniformInverseGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirScalarUniformInverseGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K" => cirConstantMarginalGraph hν hr j false
local notation "G" => (cirConstantMarginalGraph hν hr j false : Type)
local notation "H" => (Lp ℝ 2 w : Type)
local notation "B" => (Lp ℝ ⊤ w : Type)
local notation "Y" => (G →L[ℝ] ℝ)
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "S" => (cirClosedEnergyMarginal hν hr j false).comp (K).subtypeL
local notation "D" => (cirClosedEnergyMarginalDerivative hν hr j false).comp (K).subtypeL

noncomputable local instance cirScalarUniformInverseFixedGroup : NormedAddCommGroup G :=
  (K).normedAddCommGroup

noncomputable local instance cirScalarUniformInverseFixedSpace : NormedSpace ℝ G :=
  (K).normedSpace

noncomputable local instance cirScalarUniformInverseFormGroup : NormedAddCommGroup (G →L[ℝ] Y) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

private theorem equivalence_inverse_uniform {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] Z) {k M : ℝ} (hK : 0 ≤ M) (hk : k ≤ M) :
    (∃ E : X ≃L[ℝ] Z, E.toContinuousLinearMap = A ∧ ∀ z, ‖E.symm z‖ ≤ k*‖z‖) →
      ∃ E : X ≃L[ℝ] Z, E.toContinuousLinearMap = A ∧ ‖E.symm.toContinuousLinearMap‖ ≤ M :=
  Exists.imp fun E h => ⟨h.1,ContinuousLinearMap.opNorm_le_bound _ hK fun z =>
    (h.2 z).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))⟩

local notation "J" => cirScalarMarginalMass hν hr j

/-- The factor-marginal scalar inverse has one explicit bound throughout
the compact initial subintervals and price centers sharing a coefficient envelope. -/
theorem exists_cirScalarMarginalClassEquiv_uniform_bound {T₀ : ℝ} (hT : 0 ≤ T) (hT₀ : T ≤ T₀)
    (coeff : C(Icc (0 : ℝ) T,B × B × B × B)) {m A₀ B₀ Q₀ : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A₀) (hB : 0 ≤ B₀) (hQ : 0 ≤ Q₀)
    (hp : ∀ t, ∀ᵐ x ∂w, m ≤ (coeff t).1 x)
    (ha : ∀ t, ‖(coeff t).1‖ ≤ A₀)
    (hb : ∀ t, ‖(coeff t).2.1‖+‖(coeff t).2.2.1‖ ≤ B₀)
    (hq : ∀ t, ‖(coeff t).2.2.2‖ ≤ Q₀) :
    let k := m+B₀^2/m+2*Q₀
    let K₀ := max (Real.exp (k*T₀)/(m/2)) (1+(A₀+B₀+Q₀)*Real.exp (k*T₀)/(m/2))
    ∃ E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Lp Y 2 τ,
      E.toContinuousLinearMap = cirScalarMarginalEvolution hν hr j hT coeff ∧
        ‖E.symm.toContinuousLinearMap‖ ≤ K₀ := by
  intro k K₀
  let A := cirScalarMarginalSpatialPath hν hr j coeff
  have hNorm : ‖A‖ ≤ A₀+B₀+Q₀ := norm_cirScalarMarginalSpatialPath_uniform_le hν hr j coeff hA hB hQ ha hb hq
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hBudget : max (Real.exp (k*T)/(m/2)) (1+‖A‖*Real.exp (k*T)/(m/2)) ≤ K₀ :=
    gardingInverseBound_le_of_le hT₀ (half_pos hm) hk (norm_nonneg _) hNorm
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  exact equivalence_inverse_uniform (cirScalarMarginalEvolution hν hr j hT coeff) hK₀ hBudget
    (exists_cirScalarMarginalClassEquiv hν hr j hT coeff hm hB hQ hp hb hq)

end DufetelleMath.MathematicalFinance
