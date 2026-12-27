/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformGardingEstimate
import DufetelleMath.MathematicalFinance.CIRUniformContinuousFormNorm
import DufetelleMath.MathematicalFinance.CIRLocalClassInverse
import DufetelleMath.MathematicalFinance.CIRCenteredClassInverse

/-! Uniform inverse norms for both physical stationary CIR equations. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirUniformInverseGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirUniformInverseGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirUniformInverseFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "C" => cirHardyMultiplierBudget ν rate false

private theorem invertible_and_bound_of_equiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) {k K : ℝ} (hk : k ≤ K)
    (h : ∃ E : X ≃L[ℝ] Y, E.toContinuousLinearMap = A ∧ ∀ y, ‖E.symm y‖ ≤ k*‖y‖) :
    A.IsInvertible ∧ ∀ u, ‖u‖ ≤ K*‖A u‖ := by
  obtain ⟨E,hE,hbound⟩ := h
  refine ⟨⟨E,hE⟩,fun u => ?_⟩
  have he : E u = A u := DFunLike.congr_fun hE u
  have hu : E.symm (A u) = u := (congrArg E.symm he.symm).trans (E.symm_apply_apply u)
  calc
    ‖u‖ = ‖E.symm (A u)‖ := congrArg norm hu.symm
    _ ≤ _ := (hbound (A u)).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg (A u)))

local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "Jc" => cirCenteredGraphMass hν hr j heavy

/-- The local physical inverse has a common norm budget on initial intervals,
provided the coefficient envelope and Gårding constants are common. -/
theorem cirLocalPhysicalClassInverse_uniform_bound {T₀ : ℝ} (hT : 0 ≤ T) (hT₀ : T ≤ T₀)
    (a D c L σ q : C(Θ,B)) {κ β M K : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hM : 0 ≤ M) (hK : ‖cirSelectedHorizontalFluxCoefficientMap hν hr j heavy false‖ ≤ K)
    (hb : ∀ t, ‖(a t,D t,c t)‖ ≤ M) (hL : ∀ t, ‖L t‖ ≤ M)
    (hσ : ∀ t, ‖σ t‖ ≤ M) (hq : ∀ t, ‖q t‖ ≤ M)
    (hG : ∀ t (u : V), κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy
      (a t) (D t) (c t) (L t) (σ t) (q t) u u + β*‖cirClosedEnergyGraph_component ν rate μe 0 u‖^2) :
    let b := boundedBochnerTimePath hT
    let A := zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j heavy false (b a) (b D) (b c) (b L) (b σ) (b q) 0)
    let D₀ := K*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M
    let K₀ := max (Real.exp ((2*β)*T₀)/κ) (1+D₀*Real.exp ((2*β)*T₀)/κ)
    A.IsInvertible ∧ ∀ u, ‖u‖ ≤ K₀*‖A u‖ := by
  intro b A D₀ K₀
  let P := cirContinuousSelectedSpatialForm hν hr ξ j heavy false a D c L σ q
  have hP : ‖P‖ ≤ D₀ := norm_cirContinuousSelectedSpatialForm_uniform_le hν hr ξ j heavy false
    a D c L σ q hM hK hb hL hσ hq
  have hB := gardingInverseBound_le_of_le hT₀ hκ (show 0 ≤ 2*β by positivity) (norm_nonneg P) hP
  have hE := exists_cirLocalPhysicalClassEquiv_of_continuousCoefficients hν hr ξ j heavy hT a D c L σ q hκ hβ hG
  exact invertible_and_bound_of_equiv A hB hE

/-- The centered physical inverse has a common norm budget on initial intervals,
provided the coefficient envelope and Gårding constants are common. -/
theorem cirCenteredPhysicalClassInverse_uniform_bound {T₀ : ℝ} (hT : 0 ≤ T) (hT₀ : T ≤ T₀)
    (a D c L σ q : C(Θ,B)) {κ β M K : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hM : 0 ≤ M) (hK : ‖cirSelectedHorizontalFluxCoefficientMap hν hr j heavy true‖ ≤ K)
    (hb : ∀ t, ‖(a t,D t,c t)‖ ≤ M) (hL : ∀ t, ‖L t‖ ≤ M)
    (hσ : ∀ t, ‖σ t‖ ≤ M) (hq : ∀ t, ‖q t‖ ≤ M)
    (hG : ∀ t (u : V), cirClosedEnergyMarginal hν hr j heavy u = 0 →
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j heavy
      (a t) (D t) (c t) (L t) (σ t) (q t) u u + β*‖cirClosedEnergyGraph_component ν rate μe 0 u‖^2) :
    let b := boundedBochnerTimePath hT
    let A := zeroTraceEvolutionOfClass Jc (cirCenteredTranslatedBochnerForm hν hr ξ j heavy (b a) (b D) (b c) (b L) (b σ) (b q) 0)
    let D₀ := K*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M
    let K₀ := max (Real.exp ((2*β)*T₀)/κ) (1+D₀*Real.exp ((2*β)*T₀)/κ)
    A.IsInvertible ∧ ∀ u, ‖u‖ ≤ K₀*‖A u‖ := by
  intro b A D₀ K₀
  let P := cirContinuousSelectedSpatialForm hν hr ξ j heavy true a D c L σ q
  have hP : ‖P‖ ≤ D₀ := norm_cirContinuousSelectedSpatialForm_uniform_le hν hr ξ j heavy true
    a D c L σ q hM hK hb hL hσ hq
  have hB := gardingInverseBound_le_of_le hT₀ hκ (show 0 ≤ 2*β by positivity) (norm_nonneg P) hP
  have hE := exists_cirCenteredPhysicalClassEquiv_of_continuousCoefficients hν hr ξ j heavy hT a D c L σ q hκ hβ hG
  exact invertible_and_bound_of_equiv A hB hE

end DufetelleMath.MathematicalFinance
