/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullTranslatedBochnerForm
import DufetelleMath.MathematicalFinance.CIRPhysicalEvolutionOrbitEquation

/-! Price differentiability of the complete light CIR evolution. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFullOrbitEquationGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFullOrbitEquationGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "P" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j false τ d
local notation "Pu" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d false
local notation "Q" => fun d : ℝ => cirClosedEnergyGraph_priceShiftDual hν hr j d false
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)

/-- Translation of the full physical light solution satisfies the exact
translated weak equation, with its scalar marginal retained. -/
theorem cirFullLightPhysicalEvolutionOrbit_eq (a D c L q : W) (f : F) (g : G)
    (hg : zeroTraceEvolutionOfClass J (cirFullLinearizedBochnerSpatialForm hν hr ξ j a D c L q) g =
      cirBochnerTranslatedFluxLoad hν hr j false L 0 f 0) (d : ℝ) :
    zeroTraceEvolutionOfClass J (cirFullTranslatedBochnerSpatialForm hν hr ξ j a D c L q d)
      (cirZeroTracePriceShift hν hr j false d g) = cirBochnerTranslatedFluxLoad hν hr j false L 0 f d := by
  let V := cirClosedEnergyGraph ν rate μe
  let A := cirFullTranslatedBochnerSpatialForm hν hr ξ j a D c L q
  let F' := cirBochnerTranslatedFluxLoad hν hr j false L 0 f
  have h₀ : A 0 = cirFullLinearizedBochnerSpatialForm hν hr ξ j a D c L q :=
    cirFullTranslatedBochnerSpatialForm_zero hν hr ξ j a D c L q
  have hg' : zeroTraceEvolutionOfClass J (A 0) g = F' 0 :=
    (congrArg (fun e => zeroTraceEvolutionOfClass J e g) h₀).trans hg
  exact @zeroTraceEvolutionOfClass_graphMap_eq_load V _ _ (cirClosedEnergyGraph_completeSpace ν rate μe) T
    J (Pu d) (Q d) (hilbertPivotMass_comp_cirPriceShift hν hr j d false) (A 0) (A d) (F' 0) (F' d) g
    (cirFullTranslatedBochnerSpatialForm_intertwines hν hr ξ j a D c L q d)
    (cirBochnerTranslatedFluxLoad_intertwines hν hr j false L 0 f d) hg'

end

end DufetelleMath.MathematicalFinance
