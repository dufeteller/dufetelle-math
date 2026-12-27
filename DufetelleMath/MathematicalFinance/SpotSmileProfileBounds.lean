/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Bounds in the physical trigonometric smile coordinates. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Two physical relative-variance coordinates on one time cell. -/
noncomputable def spotSmileTrigProfile (q u v x : ℝ) : ℝ :=
  u*Real.cos (q*x)+v*Real.sin (q*x)

theorem spotSmileTrigProfile_hasDerivAt (q u v x : ℝ) :
    HasDerivAt (spotSmileTrigProfile q u v)
      (q*(-u*Real.sin (q*x)+v*Real.cos (q*x))) x := by
  have h := (hasDerivAt_id x).const_mul q
  convert (h.cos.const_mul u).add (h.sin.const_mul v) using 1
  · rfl
  · simp only [id_eq,mul_one]
    ring

/-- The two row constants are 2 and twice the absolute frequency;
the resulting physical variance is bounded away from zero for radius
less than one half. -/
theorem spotSmileTrigProfile_bounds (q u v x : ℝ) {r : ℝ}
    (hu : |u| ≤ r) (hv : |v| ≤ r) :
    |spotSmileTrigProfile q u v x| ≤ 2*r ∧
      |deriv (spotSmileTrigProfile q u v) x| ≤ 2*|q| * r ∧
      1-2*r ≤ 1+spotSmileTrigProfile q u v x := by
  have hCos : |Real.cos (q*x)| ≤ 1 := Real.abs_cos_le_one _
  have hSin : |Real.sin (q*x)| ≤ 1 := Real.abs_sin_le_one _
  have h₀ : |spotSmileTrigProfile q u v x| ≤ 2*r := by
    refine (abs_add_le _ _).trans ?_
    have h₁ := (mul_le_of_le_one_right (abs_nonneg u) hCos).trans hu
    have h₂ := (mul_le_of_le_one_right (abs_nonneg v) hSin).trans hv
    rw [abs_mul,abs_mul]
    linarith only [h₁,h₂]
  refine ⟨h₀,?_,by linarith only [(abs_le.mp h₀).1]⟩
  rw [(spotSmileTrigProfile_hasDerivAt q u v x).deriv,abs_mul]
  have h₁ : |-u*Real.sin (q*x)| ≤ r := by
    rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg u) hSin).trans hu
  have h₂ : |v*Real.cos (q*x)| ≤ r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg v) hCos).trans hv
  have h₃ := (abs_add_le (-u*Real.sin (q*x)) (v*Real.cos (q*x))).trans (add_le_add h₁ h₂)
  nlinarith only [mul_le_mul_of_nonneg_left h₃ (abs_nonneg q)]

/-- The exact volatility change can be bounded in absolute value using
only a lower bound for the squared leverage. -/
theorem abs_sqrt_one_add_sub_one_le {u b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1+u) :
    |Real.sqrt (1+u)-1| ≤ |u|/(1+Real.sqrt b) := by
  have hSQ := Real.sq_sqrt (hb.trans hu)
  have hE : Real.sqrt (1+u)-1 = u/(1+Real.sqrt (1+u)) := by
    rw [eq_div_iff (by positivity)]
    nlinarith only [hSQ]
  rw [hE,abs_div,abs_of_pos (by positivity : 0 < 1+Real.sqrt (1+u))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (add_le_add_right (Real.sqrt_le_sqrt hu) 1)

end DufetelleMath.MathematicalFinance
