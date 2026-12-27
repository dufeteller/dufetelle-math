/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullTranslatedBochnerForm
import DufetelleMath.MathematicalFinance.CIRLocalTranslatedEvolutionRegularity

/-! Price differentiability of the complete light CIR evolution. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFullOrbitHigherGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFullOrbitHigherGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

/-- The complete light solution inherits the joint price differentiability of
its five physical coefficient paths and its normalized forcing. -/
theorem contDiff_cirFullLightPhysicalEvolutionOrbit (a D c L q : W) (f : F) (g : G) (n : ℕ)
    (hCoeff : ∀ b ∈ ({a,D,c,L,q} : Set W), ContDiff ℝ n (fun d => P d b))
    (hFlux : ContDiff ℝ n (fun d => cirBochnerPriceShiftFluxPair hν hr j false d f))
    (hInv : (zeroTraceEvolutionOfClass J (cirFullLinearizedBochnerSpatialForm hν hr ξ j a D c L q)).IsInvertible)
    (hg : zeroTraceEvolutionOfClass J (cirFullLinearizedBochnerSpatialForm hν hr ξ j a D c L q) g =
      cirBochnerTranslatedFluxLoad hν hr j false L 0 f 0) :
    ContDiff ℝ n (fun d => cirZeroTracePriceShift hν hr j false d g) := by
  let _ : CompleteSpace (cirClosedEnergyGraph ν rate μe) := cirClosedEnergyGraph_completeSpace ν rate μe
  let A := cirFullTranslatedBochnerSpatialForm hν hr ξ j a D c L q
  let F₀ := cirBochnerTranslatedFluxLoad hν hr j false L 0 f
  have hA := contDiff_cirFullTranslatedBochnerSpatialForm hν hr ξ j a D c L q n hCoeff
  have hZero : ContDiff ℝ n (fun d => P d (0 : W)) := by
    simpa only [map_zero] using (contDiff_const : ContDiff ℝ n (fun _ : ℝ => (0 : W)))
  have hF := contDiff_cirBochnerTranslatedFluxLoad hν hr j false L 0 f n (hCoeff L (by simp)) hZero hFlux
  have h₀ : A 0 = cirFullLinearizedBochnerSpatialForm hν hr ξ j a D c L q :=
    cirFullTranslatedBochnerSpatialForm_zero hν hr ξ j a D c L q
  have hg' : zeroTraceEvolutionOfClass J (A 0) g = F₀ 0 :=
    (congrArg (fun e => zeroTraceEvolutionOfClass J e g) h₀).trans hg
  have hI : (zeroTraceEvolutionOfClass J (A 0)).IsInvertible := by
    simpa only [h₀] using hInv
  have he (d : ℝ) : (Q d).compLpL 2 τ (zeroTraceEvolutionOfClass J (A 0) g) = F₀ d :=
    (congrArg ((Q d).compLpL 2 τ) hg').trans
      (cirBochnerTranslatedFluxLoad_intertwines hν hr j false L 0 f d).symm
  have hData : ContDiff ℝ n (fun d => (Q d).compLpL 2 τ (zeroTraceEvolutionOfClass J (A 0) g)) := by
    rwa [funext he]
  exact (contDiff_classEvolutionOrbit J Pu Q (fun d => hilbertPivotMass_comp_cirPriceShift hν hr j d false)
    (cirClosedEnergyGraph_priceShift_add hν hr j false) (cirClosedEnergyGraph_priceShiftDual_add hν hr j false)
    A g n hA (cirFullTranslatedBochnerSpatialForm_intertwines hν hr ξ j a D c L q) hI hData).1

end

end DufetelleMath.MathematicalFinance
