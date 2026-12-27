/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetSystem
import DufetelleMath.MathematicalFinance.CIRCompensatedJetResolution

/-! The compensated equation on every initial interval with one fixed cutoff. -/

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

variable {a b ξ : ℝ} (ha : 0 < a) (hb : 1 ≤ b)

/-- The compensated equations restricted to the initial intervals of a fixed horizon. -/
noncomputable def cirCompensatedJetFamily (ξ : ℝ) :
    ∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val :=
  fun t j => cirCompensatedJetEquation hν hr ξ ha hb (j : ℝ) t.property.1

/-- All four estimates for the actual compensated equations hold below one variance
threshold, independently of the order and of the choice of initial interval. -/
theorem cirCompensatedJetFamily_system (hξ : 0 < ξ)
    (ha₀ : a ≤ cirCompensatedGaussianHigherPhysicalInverseCap hb hν hr hξ) (n : ℕ) :
    CIRPhysicalJetSystem hν hr T₀ n (cirCompensatedJetFamily hν hr T₀ ha hb ξ) := by
  refine ⟨?_,?_,?_,?_⟩
  · have H := exists_cirCompensatedJetResolution ha hb hν hr hξ T₀ ha₀
    refine H.elim fun B₀ h => h.elim fun B₁ hu => ⟨B₀,B₁,hu.1,hu.2.1,?_⟩
    exact fun t j => hu.2.2 (j : ℝ) t.property.1 t.property.2
  · exact fun t => cirCompensatedJetEquation_centered hν hr ha hb ξ t.property.1
  · exact fun t T htT j => cirCompensatedJetEquation_causal hν hr j htT ha hb ξ t.property.1
  · exact cirCompensatedJetEquation_estimates hν hr (fun p : I × ℤ => (p.2 : ℝ)) (fun p => p.1.val)
      ha hb hξ (fun p => p.1.property.1) n

end DufetelleMath.MathematicalFinance
