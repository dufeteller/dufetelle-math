/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformCompatibleFamily
import Foundations.Analysis.TimeContinuousImageGraphMap
import DufetelleMath.MathematicalFinance.CIRPriceCenterEquivalence

/-! Uniformly localized CIR energy states with compatible continuous pivots. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirUniformTimeEnergyGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirUniformTimeEnergyGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "μ" => fun j : ℤ => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "S" => fun j : ℤ => cirClosedEnergyGraph_component ν rate (μ j) 0
local notation "V" => fun j : ℤ => (cirClosedEnergyGraph ν rate (μ j) : Type)
local notation "H" => fun j : ℤ => (Lp ℝ 2 (μ j) : Type)
local notation "G" => fun j : ℤ => (timeContinuousImageGraph hT (S j) : Type)

/-- Change of center in the price-factor pivot retains the physical value. -/
noncomputable def cirEnergyPivot_changeCenter (j k : ℤ) : H j →L[ℝ] H k :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (cirEnergyMeasure_center_le hν hr (j : ℝ) (k : ℝ) heavy)

theorem cirClosedEnergyGraph_changeCenter_comp_state (j k : ℤ) :
    (S k).comp (cirClosedEnergyGraph_changeCenter hν hr (j : ℝ) (k : ℝ) heavy) =
      (cirEnergyPivot_changeCenter hν hr heavy j k).comp (S j) := by
  ext u : 1
  apply Lp.ext
  exact (cirClosedEnergyGraph_changeCenter_component_ae hν hr (j : ℝ) (k : ℝ) heavy 0 u).trans
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
      (cirEnergyMeasure_center_le hν hr (j : ℝ) (k : ℝ) heavy) (S j u)).symm

/-- The continuous pivot and the energy class change weight together,
without changing either physical representative. -/
noncomputable def cirTimeEnergy_changeCenter (j k : ℤ) : G j →L[ℝ] G k :=
  timeContinuousImageGraphMap hT (S j) (S k) (cirClosedEnergyGraph_changeCenter hν hr (j : ℝ) (k : ℝ) heavy)
    (cirEnergyPivot_changeCenter hν hr heavy j k) (cirClosedEnergyGraph_changeCenter_comp_state hν hr heavy j k)

/-- Uniformly bounded compatible time-energy families at a fixed factor weight. -/
noncomputable def cirUniformTimeEnergyFamily : Submodule ℝ (lp G ⊤) :=
  @uniformCompatibleFamily ℤ G (fun j => (timeContinuousImageGraph hT (S j)).normedAddCommGroup)
    (fun j => (timeContinuousImageGraph hT (S j)).normedSpace) (cirTimeEnergy_changeCenter hν hr hT heavy)

/-- The uniformly localized space is complete at either stationary factor weight. -/
theorem completeSpace_cirUniformTimeEnergyFamily : CompleteSpace (cirUniformTimeEnergyFamily hν hr hT heavy) := by
  let cV (j : ℤ) : CompleteSpace (V j) := cirClosedEnergyGraph_completeSpace ν rate (μ j)
  let cG (j : ℤ) : CompleteSpace (G j) :=
    @completeSpace_timeContinuousImageGraph (V j) (H j) _ _ _ _ (cV j) inferInstance T hT (S j)
  exact @completeSpace_uniformCompatibleFamily ℤ G (fun j => inferInstance) (fun j => inferInstance)
    cG (cirTimeEnergy_changeCenter hν hr hT heavy)

/-- Assemble compatible local time-energy states with the common budget. -/
theorem exists_cirUniformTimeEnergyFamily_of_bound (u : ∀ j, G j) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ j, ‖u j‖ ≤ C) (he : ∀ j k, cirTimeEnergy_changeCenter hν hr hT heavy j k (u j) = u k) :
    ∃ U : cirUniformTimeEnergyFamily hν hr hT heavy, ‖U‖ ≤ C ∧ ∀ j, U.val j = u j :=
  @exists_uniformCompatibleFamily_of_bound ℤ G (fun j => (timeContinuousImageGraph hT (S j)).normedAddCommGroup)
    (fun j => (timeContinuousImageGraph hT (S j)).normedSpace) (cirTimeEnergy_changeCenter hν hr hT heavy) u C hC hB he

end DufetelleMath.MathematicalFinance
