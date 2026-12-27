/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LinearContinuation
import Mathlib.Topology.Order.IntermediateValue

/-! The method of continuity on the unit interval. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A uniform lower bound along the unit interval propagates invertibility
from the initial operator to the terminal operator. -/
theorem isInvertible_of_uniform_path_bound (P : ℝ → X →L[ℝ] Y) (hc : Continuous P)
    (h₀ : (P 0).IsInvertible) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖x‖ ≤ C * ‖P t x‖) :
    (P 1).IsInvertible := by
  let I := Set.Icc (0 : ℝ) 1
  let a : I := ⟨0, le_rfl, zero_le_one⟩
  let b : I := ⟨1, zero_le_one, le_rfl⟩
  exact isInvertible_of_uniform_bound (fun t : I => P t.val) (hc.comp continuous_subtype_val)
    ⟨C, hC⟩ (fun t => hb t.val t.property) (p₀ := a) h₀ b

end DufetelleMath.Analysis
