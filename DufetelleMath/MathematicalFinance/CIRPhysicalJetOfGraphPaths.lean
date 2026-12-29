/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedGraphJetEstimates

/-! Pass from translated operator paths to the physical estimates in the two different derivative orders. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

noncomputable local instance cirPhysicalJetTimeGroup (ν rate j T : ℝ) (w : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)] :
    NormedAddCommGroup (cirPhysicalJetTimeGraph ν rate j T w) :=
  (zeroTraceTimeGraph (μ := cirPhysicalJetTime T) (cirPhysicalJetMass ν rate j w) 0).normedAddCommGroup

noncomputable local instance cirPhysicalJetTimeSpace (ν rate j T : ℝ) (w : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)] :
    NormedSpace ℝ (cirPhysicalJetTimeGraph ν rate j T w) :=
  (zeroTraceTimeGraph (μ := cirPhysicalJetTime T) (cirPhysicalJetMass ν rate j w) 0).normedSpace

abbrev CIRPhysicalJetPaths (ν rate j T : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] :=
  PairedGraphPaths (cirPhysicalJetSource ν rate j T false) (cirPhysicalJetSource ν rate j T true)
    (cirPhysicalJetTimeGraph ν rate j T false) (cirPhysicalJetTimeGraph ν rate j T true)
    (cirPhysicalJetDual ν rate j T false) (cirPhysicalJetDual ν rate j T true)

def IsCIRPhysicalJetTranslation {ν rate j T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    (P : CIRPhysicalJetEquation ν rate j T) (M : CIRPhysicalJetPaths ν rate j T) : Prop :=
  M.Realizes (cirBochnerPriceShiftFluxPair hν hr j false) (cirBochnerPriceShiftFluxPair hν hr j true)
    (cirZeroTracePriceShift hν hr j false) (cirZeroTracePriceShift hν hr j true) P

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) true)]

local notation "G[" i "," w "]" => cirPhysicalJetTimeGraph ν rate (j i) (T i) w
local notation "Q[" w "]" => fun i => cirBochnerPriceShiftFluxPair (T := T i) hν hr (j i) w
local notation "S[" w "]" => fun i => cirZeroTracePriceShift (T := T i) hν hr (j i) w

theorem cirPhysicalJetEstimates_of_graphPaths {n : ℕ}
    (P : ∀ i, CIRPhysicalJetEquation ν rate (j i) (T i))
    (M : ∀ i, CIRPhysicalJetPaths ν rate (j i) (T i))
    (hm : ∀ i, IsCIRPhysicalJetTranslation hν hr (P i) (M i))
    (hj : HasPairedGraphJets n M) :
    CIRPhysicalJetEstimates hν hr j T n P := by
  let _ : ∀ i, CompleteSpace (G[i,false]) :=
    fun i => completeSpace_zeroTraceTimeGraph (cirPhysicalJetMass ν rate (j i) false) 0
  let _ : ∀ i, CompleteSpace (G[i,true]) :=
    fun i => completeSpace_zeroTraceTimeGraph (cirPhysicalJetMass ν rate (j i) true) 0
  intro a b ha hb E X data f g hd hρ hf hg
  exact exists_pairedGraphJetEstimates
    (F₀ := fun i => cirPhysicalJetSource ν rate (j i) (T i) false)
    (F₁ := fun i => cirPhysicalJetSource ν rate (j i) (T i) true)
    (G₀ := fun i => G[i,false]) (G₁ := fun i => G[i,true])
    (Y₀ := fun i => cirPhysicalJetDual ν rate (j i) (T i) false)
    (Y₁ := fun i => cirPhysicalJetDual ν rate (j i) (T i) true)
    M P (Q[false]) (Q[true]) (S[false]) (S[true])
    (fun i => cirZeroTracePriceShift_add hν hr (j i) false)
    (fun i => cirZeroTracePriceShift_add hν hr (j i) true) hm hj
    (ρ := fun i => cirBochnerFluxData_restrictHeavy (T := T i) hν hr (j i))
    (m := fun i => cirPhysicalJetMatches (T := T i) hν hr (j i))
    ha hb E data f g hd hρ hf hg

end DufetelleMath.MathematicalFinance
