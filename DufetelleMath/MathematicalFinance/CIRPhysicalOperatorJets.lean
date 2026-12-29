/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetOfGraphPaths

/-! Uniform bounds for the five paths on physical bands with different terminal times. -/
open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

attribute [local instance] cirPhysicalJetTimeGroup cirPhysicalJetTimeSpace

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) true)]

def HasCIRPhysicalOperatorJets (n : ℕ)
    (M : ∀ i, CIRPhysicalJetPaths ν rate (j i) (T i)) : Prop :=
  HasPairedGraphJets n M

theorem cirPhysicalJetEstimates_of_operatorJets {n : ℕ}
    (P : ∀ i, CIRPhysicalJetEquation ν rate (j i) (T i))
    (M : ∀ i, CIRPhysicalJetPaths ν rate (j i) (T i))
    (hm : ∀ i, IsCIRPhysicalJetTranslation hν hr (P i) (M i))
    (hj : HasCIRPhysicalOperatorJets (ν := ν) (rate := rate) j T n M) :
    CIRPhysicalJetEstimates hν hr j T n P :=
  cirPhysicalJetEstimates_of_graphPaths hν hr j T P M hm hj

end DufetelleMath.MathematicalFinance
