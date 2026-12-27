/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms
import DufetelleMath.MathematicalFinance.CIRSpatialCoefficientPerturbation
import DufetelleMath.MathematicalFinance.CIRPhysicalBochnerFluxIncrement

/-! Uniform spatial commutator and flux-load constants over price centers. -/

open MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirUniformBudgetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirUniformBudgetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)

/-- The spatial perturbation budget depends only on the common physical
parameter bounds, once the normalized current map has a uniform budget. -/
theorem cirSpatialCoefficientPerturbationConstant_uniform_le
    (P : (B × B × B) →L[ℝ] V →L[ℝ] H) {M D : ℝ} (hM : 0 ≤ M) (hD : ‖P‖ ≤ D) :
    let C := cirHardyMultiplierBudget ν rate false
    let L := Real.sqrt (rate/ν)*C
    cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy P M ≤
      D*(1+L*M)+D*M*L+(ξ^2/2)*C+1 := by
  intro C L
  let X := cirClosedEnergyGraph_component ν rate μe 1
  let Y := cirClosedEnergyGraph_component ν rate μe 2
  let S := cirClosedEnergyGraph_component ν rate μe 0
  let U := cirFluxTestScoreCoefficientMap hν hr j heavy false
  let W := cirFluxTestScoreCoefficientMap hν hr j heavy true
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) hC
  have hD₀ : 0 ≤ D := (norm_nonneg P).trans hD
  have hX : ‖X‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 1
  have hY : ‖Y‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 2
  have hS : ‖S‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 0
  have hU : ‖U‖ ≤ L := norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j heavy false
  have hW : ‖W‖ ≤ C := by simpa only [ite_true,one_mul] using
    norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j heavy true
  have hG : ‖(ξ^2/2) • Y‖ ≤ ξ^2/2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ξ^2/2)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hY (show 0 ≤ ξ^2/2 by positivity)
  change ‖P‖*(‖X‖+‖U‖*M)+‖P‖*M*‖U‖+‖(ξ^2/2) • Y‖*‖W‖+‖S‖*‖S‖ ≤ _
  calc
    _ ≤ D*(1+L*M)+D*M*L+(ξ^2/2)*C+1*1 := by gcongr
    _ = _ := by rw [one_mul]

/-- The norm budget of the physical Bochner source is uniform in the price
center at both stationary factor weights. -/
theorem cirPhysicalFluxPairSourceBound_uniform_le (M : ℝ≥0) :
    (cirPhysicalFluxPairSourceBound hν hr j heavy M : ℝ) ≤
      2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M := by
  let C := cirHardyMultiplierBudget ν rate false
  let L := Real.sqrt (rate/ν)*C
  let X := cirClosedEnergyGraph_component ν rate μe 1
  let Y := cirClosedEnergyGraph_component ν rate μe 2
  let U := cirFluxTestScoreCoefficientMap hν hr j heavy false
  let W := cirFluxTestScoreCoefficientMap hν hr j heavy true
  have hX : ‖X‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 1
  have hY : ‖Y‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 2
  have hU : ‖U‖ ≤ L := norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j heavy false
  have hW : ‖W‖ ≤ C := by simpa only [ite_true,one_mul] using
    norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j heavy true
  change ‖X‖+‖U‖*(M : ℝ)+(‖Y‖+‖W‖*(M : ℝ)) ≤ _
  refine (add_le_add (add_le_add hX (mul_le_mul_of_nonneg_right hU M.coe_nonneg))
    (add_le_add hY (mul_le_mul_of_nonneg_right hW M.coe_nonneg))).trans_eq ?_
  dsimp only [L]
  ring

end DufetelleMath.MathematicalFinance
