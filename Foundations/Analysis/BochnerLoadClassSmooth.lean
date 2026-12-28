/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerOperatorFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth evaluation of a bounded time-dependent load operator. -/

open MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The continuous bilinear evaluation of a bounded operator class preserves
parameter regularity after applying it to a Bochner field. -/
theorem contDiffAt_lpTopOperatorFamily_apply {α X Y P : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A : P → Lp (X →L[ℝ] Y) ⊤ μ} {f : P → Lp X p μ} {n : ℕ∞ω} {d : P}
    (hA : ContDiffAt ℝ n A d) (hf : ContDiffAt ℝ n f d) :
    ContDiffAt ℝ n (fun t => lpTopOperatorFamily μ p (A t) (f t)) d := by
  let M : Lp (X →L[ℝ] Y) ⊤ μ →L[ℝ] Lp X p μ →L[ℝ] Lp Y p μ := lpTopOperatorFamily μ p
  have hM : ContDiff ℝ n M := M.contDiff
  have he : ContDiffAt ℝ n (fun t => M (A t)) d := hM.contDiffAt.comp d hA
  exact he.clm_apply hf

end DufetelleMath.Analysis
