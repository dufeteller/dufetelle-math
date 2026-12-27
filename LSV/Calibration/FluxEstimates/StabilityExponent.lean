/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LSV.FluxEstimates

/-- Select the positive and inverse moment orders to obtain exactly the chosen
Hölder exponent in the common-variance estimate. -/
theorem stability_exponent_eq (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ β r : ℝ, 0 < β ∧ 1 < r ∧ β * (r - 1) / (r * (1 + β)) = η := by
  let β := 2 * η / (1 - η)
  have hden : 0 < 1 - η := sub_pos.mpr hη1
  have hβ : 0 < β := div_pos (mul_pos (by norm_num) hη) hden
  have hr : 0 < β + 2 := by linarith
  have hb : 0 < 1 + β := by linarith
  refine ⟨β, β + 2, hβ, by linarith, ?_⟩
  calc
    _ = β / (β + 2) := by
      field_simp [hr.ne', hb.ne'] <;> ring
    _ = η := by
      dsimp only [β]
      field_simp [hden.ne'] <;> ring

end LSV.FluxEstimates
