/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! A contractive linear observation preserves every finite scalar-parameter jet bound. -/

open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A nonexpansive linear observation cannot increase the norm of an
iterated derivative of a one-parameter path. -/
theorem norm_iteratedDeriv_of_contractive_observation
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (F : ℝ → X) {n : ℕ} {d : ℝ} (hF : ContDiffAt ℝ n F d)
    (hL : ∀ x, ‖L x‖ ≤ ‖x‖) :
    ‖iteratedDeriv n (L ∘ F) d‖ ≤ ‖iteratedDeriv n F d‖ := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [L.iteratedFDeriv_comp_left hF (show (n : ℕ∞ω) ≤ n from le_rfl)]
  exact hL _

end DufetelleMath.Analysis
