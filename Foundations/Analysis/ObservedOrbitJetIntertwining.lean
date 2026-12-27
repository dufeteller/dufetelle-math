/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Passing a common observed path identity to its finite price jets. -/

open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

private theorem observed_iteratedDeriv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (F : ℝ → X) {n : ℕ} (hF : ContDiff ℝ n F) :
    iteratedDeriv n (L ∘ F) 0 = L (iteratedDeriv n F 0) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [L.iteratedFDeriv_comp_left hF.contDiffAt (show (n : ℕ∞ω) ≤ n from le_rfl)]
  rfl

/-- A common bounded observation of two smooth paths has identical
observed price jets at every shared order. -/
theorem observed_iteratedDeriv_eq {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (F : ℝ → X) (G : ℝ → Y) {n : ℕ}
    (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) (h : ∀ t, A (F t) = B (G t)) :
    A (iteratedDeriv n F 0) = B (iteratedDeriv n G 0) :=
  (observed_iteratedDeriv A F hF).symm.trans
    ((congrArg (fun f => iteratedDeriv n f 0) (funext h : A ∘ F = B ∘ G)).trans (observed_iteratedDeriv B G hG))

end DufetelleMath.Analysis
