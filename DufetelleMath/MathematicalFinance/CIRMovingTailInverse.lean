/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTailPotential
import Foundations.Analysis.TailCompensatedEvolutionInverse
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms
import Foundations.Analysis.BoundedBochnerTimePath
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The fixed-pivot evolution inverse after adding the moving-tail potential. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirMovingInverseGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMovingInverseGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "D" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "P" => cirMovingTailPotential hν hr j heavy

noncomputable local instance cirMovingInverseFormGroup : NormedAddCommGroup (V →L[ℝ] Y) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- An operator norm bound for the fixed-pivot tail potential. -/
theorem norm_cirMovingTailPotential_le :
    ‖P‖ ≤ (cirHardyMultiplierBudget ν rate false)^2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) (norm_nonneg _)) fun v => ?_
  rw [Real.norm_eq_abs]
  exact abs_cirMovingTailPotential_apply_le hν hr j heavy u v

/-- The compensated fixed-pivot form has a quantitative bounded
coefficient-class inverse whenever the tilt speed absorbs the factor-tail
cost of the remaining spatial form. -/
theorem exists_cirMovingTailClassEquiv (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T,V →L[ℝ] Y)) {κ β C L : ℝ}
    (hκ : 0 < κ) (hβ : 0 ≤ β) (hL₀ : 0 ≤ L) (hL : C ≤ L/2)
    (hA : ∀ t u, κ*‖u‖^2 ≤ A t u u+β*‖S u‖^2+C*‖D u‖^2) :
    let A₁ := A + ContinuousMap.const (Icc (0 : ℝ) T) ((L/2) • P)
    let B := ‖A‖ + L/2*(cirHardyMultiplierBudget ν rate false)^2
    ∃ E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Lp Y 2 τ,
      E.toContinuousLinearMap = zeroTraceEvolutionOfClass J (boundedBochnerTimePath hT A₁) ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp ((2*β)*T)/κ) (1+B*Real.exp ((2*β)*T)/κ)*‖F‖ := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μe) := inferInstance
  let N : NormedAddCommGroup V := (cirClosedEnergyGraph ν rate μe).normedAddCommGroup
  let I : @InnerProductSpace ℝ V _ N.toSeminormedAddCommGroup := inferInstance
  let C₁ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let Z : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μe))
  have hd : ‖D‖ ≤ cirHardyMultiplierBudget ν rate false :=
    norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false
  exact @exists_tailCompensatedEvolutionClassEquiv V (Lp ℝ 2 μe) (Lp ℝ 2 μe) N I C₁ Z _ _ _ _ T hT S
    (cirClosedEnergyGraph_state_injective hν hr j heavy) D A κ β C (L/2)
    (cirHardyMultiplierBudget ν rate false) hκ hβ (by positivity) hL hd hA

end DufetelleMath.MathematicalFinance
