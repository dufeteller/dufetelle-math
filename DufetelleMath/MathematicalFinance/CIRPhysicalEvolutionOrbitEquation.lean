/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ClassEvolutionOrbitEquation
import DufetelleMath.MathematicalFinance.CIRCenteredTranslatedEvolutionRegularity
import DufetelleMath.MathematicalFinance.CIRLocalTranslatedEvolutionRegularity

/-! Exact translated equations for the stationary physical CIR time graphs. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPhysicalOrbitEquationGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalOrbitEquationGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "Jc" => cirCenteredGraphMass hν hr j heavy
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy
local notation "Q" => fun d : ℝ => cirClosedEnergyGraph_priceShiftDual hν hr j d heavy
local notation "Pc" => fun d : ℝ => cirCenteredGraph_priceShift hν hr j d heavy
local notation "Qc" => cirCenteredGraph_priceShiftDual hν hr j heavy

/-- An orbit of the centered zero-trace solution satisfies the exact
physical evolution with translated form and translated normalized load. -/
theorem cirCenteredPhysicalEvolutionOrbit_eq (a D c L σ q : W) (f : F)
    (g : zeroTraceTimeGraph (μ := τ) Jc 0)
    (hg : zeroTraceEvolutionOfClass Jc (cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q 0) g =
      cirCenteredTranslatedBochnerLoad hν hr j heavy L σ f 0) (d : ℝ) :
    zeroTraceEvolutionOfClass Jc (cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q d)
      (cirCenteredZeroTracePriceShift hν hr j heavy d g) =
      cirCenteredTranslatedBochnerLoad hν hr j heavy L σ f d := by
  let Vc := cirCenteredGraphSubmodule hν hr j heavy
  let A := cirCenteredTranslatedBochnerForm hν hr ξ j heavy a D c L σ q
  let F' := cirCenteredTranslatedBochnerLoad hν hr j heavy L σ f
  exact @zeroTraceEvolutionOfClass_graphMap_eq_load Vc _ _ (cirCenteredGraphSubmodule_completeSpace hν hr j heavy) T
    Jc (Pc d) (Qc d) (cirCenteredGraphMass_comp_cirPriceShift hν hr j heavy d) (A 0) (A d) (F' 0) (F' d) g
    (cirCenteredTranslatedBochnerForm_intertwines hν hr ξ j heavy a D c L σ q d)
    (cirCenteredTranslatedBochnerLoad_intertwines hν hr j heavy L σ f d) hg

/-- An orbit of the local full zero-trace solution satisfies the exact
physical evolution with translated form and translated normalized load. -/
theorem cirLocalPhysicalEvolutionOrbit_eq (a D c L σ q : W) (f : F)
    (g : zeroTraceTimeGraph (μ := τ) J 0)
    (hg : zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j heavy false a D c L σ q 0) g =
      cirBochnerTranslatedFluxLoad hν hr j heavy L σ f 0) (d : ℝ) :
    zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j heavy false a D c L σ q d)
      (cirZeroTracePriceShift hν hr j heavy d g) =
      cirBochnerTranslatedFluxLoad hν hr j heavy L σ f d := by
  let V := cirClosedEnergyGraph ν rate μe
  let A := cirBochnerTranslatedSpatialForm hν hr ξ j heavy false a D c L σ q
  let F' := cirBochnerTranslatedFluxLoad hν hr j heavy L σ f
  exact @zeroTraceEvolutionOfClass_graphMap_eq_load V _ _ (cirClosedEnergyGraph_completeSpace ν rate μe) T
    J (P d) (Q d) (hilbertPivotMass_comp_cirPriceShift hν hr j d heavy) (A 0) (A d) (F' 0) (F' d) g
    (cirBochnerTranslatedSpatialForm_intertwines hν hr ξ j heavy false a D c L σ q d)
    (cirBochnerTranslatedFluxLoad_intertwines hν hr j heavy L σ f d) hg

end DufetelleMath.MathematicalFinance
