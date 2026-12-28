/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.GCongr

/-! Uniformity of the parabolic inverse budget on initial subintervals. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A common essential form norm and an upper time horizon give one
Gårding inverse budget for every shorter evolution interval. -/
theorem gardingInverseBound_le_of_le {T T₀ κ k C C₀ : ℝ}
    (hT : T ≤ T₀) (hκ : 0 < κ) (hk : 0 ≤ k) (hC : 0 ≤ C) (hC₀ : C ≤ C₀) :
    max (Real.exp (k*T)/κ) (1+C*Real.exp (k*T)/κ) ≤
      max (Real.exp (k*T₀)/κ) (1+C₀*Real.exp (k*T₀)/κ) := by
  have hExp : Real.exp (k*T) ≤ Real.exp (k*T₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT hk)
  exact max_le_max (div_le_div_of_nonneg_right hExp hκ.le)
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul hC₀ hExp (Real.exp_nonneg _) (hC.trans hC₀)) hκ.le))

end DufetelleMath.Analysis
