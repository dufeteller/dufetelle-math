/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalFluxTime
import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms
import DufetelleMath.MathematicalFinance.CIREnergyFormPerturbation
import Foundations.Analysis.GardingFormPerturbation

/-! The vertical coefficient perturbation consumes an explicit fraction of the Gårding margin. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirVerticalGardingGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirVerticalGardingSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

/-- Pair the additional normalized current with the vertical test
coordinate, including the score of the factor weight. -/
noncomputable def cirPerturbedVerticalEnergyForm (b : B × B × B) (σ : B) : V →L[ℝ] V →L[ℝ] ℝ :=
  let F := cirPerturbedVerticalFluxHardy_bilinear hν hr j heavy b
  let Y := cirClosedEnergyGraph_component ν rate μ 2
  let T := cirFluxTestScoreCoefficientMap hν hr j heavy true
  cirEnergyFluxForm F 0 (Y+T σ) 0

/-- The extra vertical form has an explicit common form norm at both weights. -/
theorem norm_cirPerturbedVerticalEnergyForm_le (b : B × B × B) (σ : B) :
    ‖cirPerturbedVerticalEnergyForm hν hr j heavy b σ‖ ≤
      cirPerturbedVerticalFluxConstant ν rate*‖b‖*(1+cirHardyMultiplierBudget ν rate false*‖σ‖) := by
  let F := cirPerturbedVerticalFluxHardy_bilinear hν hr j heavy b
  let Y := cirClosedEnergyGraph_component ν rate μ 2
  let T := cirFluxTestScoreCoefficientMap hν hr j heavy true
  have hF : ‖F‖ ≤ cirPerturbedVerticalFluxConstant ν rate*‖b‖ :=
    ((cirPerturbedVerticalFluxHardy_bilinear hν hr j heavy).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right (norm_cirPerturbedVerticalFluxHardy_bilinear_le hν hr j heavy) (norm_nonneg _))
  have hT : ‖T‖ ≤ cirHardyMultiplierBudget ν rate false := by
    simpa only [ite_true,one_mul] using norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j heavy true
  have hY : ‖Y+T σ‖ ≤ 1+cirHardyMultiplierBudget ν rate false*‖σ‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_cirClosedEnergyGraph_component_op_le 2)
      ((T.le_opNorm σ).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))))
  exact (norm_cirEnergyFluxForm_single_le F (Y+T σ)).trans
    (mul_le_mul hF hY (norm_nonneg _) ((norm_nonneg _).trans hF))

/-- The same relative Gårding margin survives at all centers when the
coefficient perturbation is bounded by the common Hardy budget. -/
theorem cirPerturbedVerticalEnergyForm_garding
    (A : V →L[ℝ] V →L[ℝ] ℝ) (b : B × B × B) (σ : B) {κ β : ℝ}
    (hA : ∀ u, κ*‖u‖^2 ≤ A u u+β*‖S u‖^2)
    (hSmall : cirPerturbedVerticalFluxConstant ν rate*‖b‖*
      (1+cirHardyMultiplierBudget ν rate false*‖σ‖) ≤ κ/2) (u : V) :
    κ/2*‖u‖^2 ≤ (A+cirPerturbedVerticalEnergyForm hν hr j heavy b σ) u u+β*‖S u‖^2 := by
  let D := cirPerturbedVerticalEnergyForm hν hr j heavy b σ
  have hD : ‖(A+D)-A‖ ≤ κ/2 := by
    have he : A+D-A = D := by
      ext u v : 2
      simp only [add_apply,sub_apply]
      ring
    exact (congrArg norm he).le.trans ((norm_cirPerturbedVerticalEnergyForm_le hν hr j heavy b σ).trans hSmall)
  have h := garding_of_spatialForm_perturbation S A (A+D) hA hD u
  rwa [show κ-κ/2 = κ/2 by ring] at h

end DufetelleMath.MathematicalFinance
