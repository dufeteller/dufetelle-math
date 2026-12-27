/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullLightOrbitEquation
import DufetelleMath.MathematicalFinance.CIRFullLightOrbitRegularity
import Foundations.Analysis.UniformZeroTraceEvolutionDerivative

/-! Uniform finite derivatives of the complete light CIR equation. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFullLightUniformPriceJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFullLightUniformPriceJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
  (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]

local notation "μe" => fun i : ι => cirEnergyMeasure ν rate (j i) false
local notation "τ" => fun i : ι => volume.restrict (Ioc 0 (T i))
local notation "V" => fun i : ι => (cirClosedEnergyGraph ν rate (μe i) : Type)
local notation "W" => fun i : ι => (Lp (Lp ℝ ⊤ (μe i)) ⊤ (τ i) : Type)
local notation "H" => fun i : ι => (Lp ℝ 2 (μe i) : Type)
local notation "F" => fun i : ι => (Lp (H i × H i) 2 (τ i) : Type)
local notation "J" => fun i : ι => hilbertPivotMass (cirClosedEnergyGraph_component ν rate (μe i) 0)
local notation "G" => fun i : ι => (zeroTraceTimeGraph (μ := τ i) (J i) 0 : Type)
local notation "P" => fun (i : ι) (d : ℝ) => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr (j i) false (τ i) d
local notation "S" => fun i : ι => cirBochnerPriceScoreCorrection (T := T i) (lt_trans zero_lt_one hν) hr (j i) false
local notation "A" => fun a D c L q (i : ι) => cirFullTranslatedBochnerSpatialForm hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i)
local notation "R" => fun L f (i : ι) => cirBochnerTranslatedFluxLoad hν hr (j i) false (L i) 0 (f i)

/-- A common physical full-light inverse and common form and load budgets
control all prescribed price derivatives simultaneously at every center and duration. -/
theorem exists_uniform_cirFullLightPhysicalPriceJet_bounds
    (a D c L q : ∀ i, W i) (f : ∀ i, F i) (g : ∀ i, G i)
    (n : ℕ) (data : ι → ℝ) (Mform Mload : ℕ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hForm : ∀ k, 0 ≤ Mform k) (hLoad : ∀ k, 0 ≤ Mload k) (hData : ∀ i, 0 ≤ data i)
    (hCoeff : ∀ i, ∀ b ∈ ({a i,D i,c i,L i,q i} : Set (W i)), ContDiff ℝ n (fun d => P i d b))
    (hFlux : ∀ i, ContDiff ℝ n (fun d => cirBochnerPriceShiftFluxPair hν hr (j i) false d (f i)))
    (hA : ∀ i k, k ≤ n → ‖iteratedDeriv k (A a D c L q i) 0‖ ≤ Mform k)
    (hR : ∀ i k, k ≤ n → ‖iteratedDeriv k (R L f i) 0‖ ≤ Mload k*data i)
    (hInv : ∀ i, (zeroTraceEvolutionOfClass (J i) (A a D c L q i 0)).IsInvertible)
    (hInvB : ∀ i u, ‖u‖ ≤ C*‖zeroTraceEvolutionOfClass (J i) (A a D c L q i 0) u‖)
    (hg : ∀ i, zeroTraceEvolutionOfClass (J i) (A a D c L q i 0) (g i) = R L f i 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ n, ∀ i, ‖iteratedDeriv k (fun d => cirZeroTracePriceShift hν hr (j i) false d (g i)) 0‖ ≤ B*data i := by
  let U (i : ι) (d : ℝ) := cirZeroTracePriceShift hν hr (j i) false d (g i)
  have hAA (i : ι) : ContDiff ℝ n (A a D c L q i) :=
    contDiff_cirFullTranslatedBochnerSpatialForm hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i) n (hCoeff i)
  have hFA (i : ι) : ContDiff ℝ n (R L f i) := by
    have hz : ContDiff ℝ n (fun d => P i d (0 : W i)) := by
      simpa only [map_zero] using (contDiff_const : ContDiff ℝ n (fun _ : ℝ => (0 : W i)))
    exact contDiff_cirBochnerTranslatedFluxLoad hν hr (j i) false (L i) 0 (f i) n
      (hCoeff i (L i) (by simp)) hz (hFlux i)
  have h₀ (i : ι) : A a D c L q i 0 = cirFullLinearizedBochnerSpatialForm hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i) :=
    cirFullTranslatedBochnerSpatialForm_zero hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i)
  have hg' (i : ι) : zeroTraceEvolutionOfClass (J i)
      (cirFullLinearizedBochnerSpatialForm hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i)) (g i) = R L f i 0 :=
    (congrArg (fun form => zeroTraceEvolutionOfClass (J i) form (g i)) (h₀ i).symm).trans (hg i)
  have hInv' (i : ι) : (zeroTraceEvolutionOfClass (J i)
      (cirFullLinearizedBochnerSpatialForm hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i))).IsInvertible :=
    Eq.mp (congrArg (fun form => (zeroTraceEvolutionOfClass (J i) form).IsInvertible) (h₀ i)) (hInv i)
  have hU (i : ι) : ContDiff ℝ n (U i) :=
    contDiff_cirFullLightPhysicalEvolutionOrbit hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i) (f i) (g i)
      n (hCoeff i) (hFlux i) (hInv' i) (hg' i)
  have he (i : ι) (d : ℝ) : zeroTraceEvolutionOfClass (J i) (A a D c L q i d) (U i d) = R L f i d :=
    cirFullLightPhysicalEvolutionOrbit_eq hν hr ξ (j i) (a i) (D i) (c i) (L i) (q i) (f i) (g i) (hg' i) d
  let N (i : ι) : NormedAddCommGroup (V i) := (cirClosedEnergyGraph ν rate (μe i)).normedAddCommGroup
  let L' (i : ι) : NormedSpace ℝ (V i) := (cirClosedEnergyGraph ν rate (μe i)).normedSpace
  change ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ n, ∀ i, ‖iteratedDeriv k (U i) 0‖ ≤ B*data i
  refine @exists_uniform_zeroTraceEvolutionOfClass_derivative_bounds ι V N L' T J (A a D c L q) (R L f)
    U n data Mform Mload C hC hForm hLoad hData ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hAA
  · exact hFA
  · exact hU
  · exact he
  · exact hInvB
  · exact fun i k _ hk => hA i k hk
  · exact hR

end DufetelleMath.MathematicalFinance
