/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerOperatorFamily
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Pointwise bounded bilinear maps of essentially bounded Bochner fields. -/

open MeasureTheory
open scoped ENNReal ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α X Y Z : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A bounded bilinear map lifts to a bounded bilinear map on essentially
bounded Bochner classes with common measure. -/
noncomputable def lpTopBilinear (B : X →L[ℝ] Y →L[ℝ] Z) :
    Lp X ⊤ μ →L[ℝ] Lp Y ⊤ μ →L[ℝ] Lp Z ⊤ μ :=
  (lpTopOperatorFamily μ ⊤).comp (B.compLpL ⊤ μ)

theorem lpTopBilinear_ae (B : X →L[ℝ] Y →L[ℝ] Z) (u : Lp X ⊤ μ) (v : Lp Y ⊤ μ) :
    lpTopBilinear B u v =ᵐ[μ] fun x => B (u x) (v x) := by
  filter_upwards [lpTopOperatorFamily_ae (B.compLpL ⊤ μ u) v,B.coeFn_compLpL u] with x ha hb
  change lpTopOperatorFamily μ ⊤ (B.compLpL ⊤ μ u) v x = B (u x) (v x)
  rw [ha,hb]

/-- Applying a pointwise continuous bilinear map preserves the parameter
regularity of two bounded Bochner fields. -/
theorem ContDiffAt.lpTopBilinear {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P → Lp X ⊤ μ} {v : P → Lp Y ⊤ μ} {n : ℕ∞ω} {x : P}
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x)
    (B : X →L[ℝ] Y →L[ℝ] Z) :
    ContDiffAt ℝ n (fun t => lpTopBilinear B (u t) (v t)) x :=
  (((DufetelleMath.Analysis.lpTopBilinear B).contDiff (n := n)).contDiffAt.comp x hu).clm_apply hv

end DufetelleMath.Analysis
