/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetEstimates
import DufetelleMath.MathematicalFinance.CIRPhysicalJetCenters
import DufetelleMath.MathematicalFinance.CIRPhysicalJetCausal

/-! Common hypotheses on the physical graph equations over an entire horizon. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (T₀ : ℝ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀

/-- Uniform local resolutions, center independence, causality and price estimates for
a prescribed family of physical coefficients on the initial intervals of one horizon. -/
def CIRPhysicalJetSystem (n : ℕ)
    (P : ∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val) : Prop :=
  (∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ t j, Nonempty (CIRPhysicalJetResolution hν hr (P t j) B₀ B₁)) ∧
  (∀ t, CIRPhysicalJetCentered hν hr (P t)) ∧
  (∀ (t T : I) (htT : t.val ≤ T.val) (j : ℤ), CIRPhysicalJetCausal hν hr j htT (P T j) (P t j)) ∧
  CIRPhysicalJetEstimates hν hr (fun p : I × ℤ => (p.2 : ℝ)) (fun p => p.1.val) n (fun p => P p.1 p.2)

end DufetelleMath.MathematicalFinance
