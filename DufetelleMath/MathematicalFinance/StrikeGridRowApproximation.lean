/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Field.Basic

/-! Replacing every strike by a nearby quoted strike in a weighted row. -/

open Filter MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure ℝ}

omit [CompleteSpace E] in
/-- Rounding strikes at distance at most `d` changes a weighted score row
by at most `d*L` times the integral of the absolute weight. -/
theorem norm_roundedStrikeRow_sub_le (u : ℝ → E) (w g : ℝ → ℝ) {d L : ℝ}
    (hL : 0 ≤ L) (hw : Integrable w μ)
    (hLip : ∀ k l, ‖u k-u l‖ ≤ L*|k-l|)
    (hGrid : ∀ᵐ k ∂μ, w k ≠ 0 → |g k-k| ≤ d)
    (h₀ : Integrable (fun k => w k • u k) μ)
    (h₁ : Integrable (fun k => w k • u (g k)) μ) :
    ‖(∫ k, w k • u (g k) ∂μ)-(∫ k, w k • u k ∂μ)‖ ≤
      (d*L)*(∫ k, |w k| ∂μ) := by
  rw [← integral_sub h₁ h₀,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hw.norm.const_mul (d*L))
  filter_upwards [hGrid] with k hk
  rw [← smul_sub,norm_smul,Real.norm_eq_abs]
  by_cases hwk : w k = 0
  · simp [hwk]
  have he : ‖u (g k)-u k‖ ≤ L*d := (hLip (g k) k).trans (mul_le_mul_of_nonneg_left (hk hwk) hL)
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring)

end DufetelleMath.MathematicalFinance
