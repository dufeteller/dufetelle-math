/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TranslationOrbitWeakLimit
import DufetelleMath.MathematicalFinance.CIRTimeGraphWeakCompactness
import DufetelleMath.MathematicalFinance.CIRFactorMomentTracePriceDerivative
import DufetelleMath.MathematicalFinance.CIRPhysicalJetEstimates

/-! Closed price-derivative estimates for the physical zero-trace time graph. -/

open Filter MeasureTheory
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "G" => cirPhysicalJetTimeGraph ν rate j T heavy
local notation "P" => cirZeroTracePriceShift (T := T) hν hr j heavy

/-- All orbit derivatives and their uniform bounds persist at a strong limit
of graph solutions. Only the states themselves have to converge strongly. -/
theorem hasPhysicalOrbitBound_of_tendsto {n : ℕ} {u : ℕ → G} {x : G} {B : ℝ}
    (hu : Tendsto u atTop (𝓝 x))
    (h : ∀ i, HasPhysicalOrbitBound n (cirPhysicalJetOrbit hν hr j heavy (u i)) B) :
    HasPhysicalOrbitBound n (cirPhysicalJetOrbit hν hr j heavy x) B := by
  have e := cirZeroTracePriceShift_zero_apply (T := T) hν hr j heavy
  have hb (i : ℕ) : ‖u i‖ ≤ B := by
    have d := (h i).2 0 (Nat.zero_le _)
    simpa only [iteratedDeriv_zero,cirPhysicalJetOrbit,e] using d
  exact contDiff_translationOrbit_of_weakLimit P
    (fun R _ => ⟨cirZeroTracePriceShiftBudget ν rate heavy R, fun _ ht =>
      norm_cirZeroTracePriceShift_le (T := T) hν hr j heavy ht⟩)
    (cirZeroTracePriceShift_add hν hr j heavy) e
    (exists_cirPhysicalJetTimeGraph_subseq_weak_of_norm_le (T := T) ν rate j heavy)
    n (le_of_tendsto hu.norm (Eventually.of_forall hb))
    (fun L => (L.continuous.tendsto x).comp hu) (fun i => (h i).1) (fun i => (h i).2)

end DufetelleMath.MathematicalFinance
