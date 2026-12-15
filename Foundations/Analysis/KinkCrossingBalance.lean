import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Balancing the band probability and the fourth-moment tail. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Equalizing the linear band bound and the inverse fourth-power tail
gives the four-fifths exponent, including the zero-perturbation case. -/
theorem le_balanced_linear_fourth_tail {A B p : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (h : ∀ v, 0 < v → p ≤ A*v+(B/v)^4) :
    p ≤ 2*A^(4/5:ℝ)*B^(4/5:ℝ) := by
  by_cases he : B = 0
  · rw [he,Real.zero_rpow (by norm_num : (4/5:ℝ) ≠ 0),mul_zero]
    by_contra! hPos
    have hh := h (p/(2*A)) (by positivity)
    rw [he,zero_div,zero_pow (by norm_num : (4:ℕ) ≠ 0),add_zero,← mul_div_assoc] at hh
    field_simp [hA.ne'] at hh
    nlinarith only [hh,hA,hPos,mul_pos hA hPos]
  have hB' : 0 < B := lt_of_le_of_ne hB (Ne.symm he)
  let v := B^(4/5:ℝ)/A^(1/5:ℝ)
  have hv : 0 < v := by dsimp only [v]; positivity
  have hAExp : A/A^(1/5:ℝ) = A^(4/5:ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one A]
    rw [← Real.rpow_sub hA,show (1:ℝ)-1/5 = 4/5 by norm_num]
  have hBExp : B/B^(4/5:ℝ) = B^(1/5:ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one B]
    rw [← Real.rpow_sub hB',show (1:ℝ)-4/5 = 1/5 by norm_num]
  have hLin : A*v = A^(4/5:ℝ)*B^(4/5:ℝ) := by
    calc
      _ = (A/A^(1/5:ℝ))*B^(4/5:ℝ) := by dsimp only [v]; ring
      _ = _ := by rw [hAExp]
  have hRatio : B/v = B^(1/5:ℝ)*A^(1/5:ℝ) := by
    dsimp only [v]
    rw [div_div_eq_mul_div]
    calc
      _ = (B/B^(4/5:ℝ))*A^(1/5:ℝ) := by ring
      _ = _ := by rw [hBExp]
  have hTail : (B/v)^4 = A^(4/5:ℝ)*B^(4/5:ℝ) := by
    rw [hRatio,mul_pow,← Real.rpow_natCast (B^(1/5:ℝ)) 4,
      ← Real.rpow_natCast (A^(1/5:ℝ)) 4,← Real.rpow_mul hA.le,
      ← Real.rpow_mul hB]
    norm_num [mul_comm]
  have hh := h v hv
  rw [hLin,hTail] at hh
  linarith only [hh]

/-- Raising the crossing budget to the conjugate Hölder power gives
the three-fifths dependence of the put gradient estimate. -/
theorem rpow_three_quarters_le_of_balanced_linear_fourth_tail
    {A B p : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (h : ∀ v, 0 < v → p ≤ A*v+(B/v)^4) :
    p^(3/4:ℝ) ≤ (2:ℝ)^(3/4:ℝ)*A^(3/5:ℝ)*B^(3/5:ℝ) := by
  refine (Real.rpow_le_rpow hp (le_balanced_linear_fourth_tail hA hB h) (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul hA.le,← Real.rpow_mul hB,show (4/5:ℝ)*(3/4) = 3/5 by norm_num]

end DufetelleMath.Analysis
