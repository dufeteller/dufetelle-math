import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic

/-! Exact aliasing on the Lobatto grid, including the endpoints. -/

open Polynomial Polynomial.Chebyshev

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A Chebyshev index is reduced modulo twice the degree and reflected into
the interpolation range. -/
def chebyshevLobattoFold (n k : ℕ) : ℕ :=
  min (k%(2*n)) (2*n-k%(2*n))

theorem chebyshevLobattoFold_le (n k : ℕ) :
    chebyshevLobattoFold n k ≤ n ∧ chebyshevLobattoFold n k ≤ k := by
  refine ⟨?_,(min_le_left _ _).trans (Nat.mod_le _ _)⟩
  unfold chebyshevLobattoFold
  omega

theorem chebyshevLobattoFold_of_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    chebyshevLobattoFold n k = k := by
  unfold chebyshevLobattoFold
  rw [Nat.mod_eq_of_lt (by omega : k < 2*n), min_eq_left (by omega)]

/-- Chebyshev polynomials with the original and folded index have identical
values at every Lobatto node. The same identity applies coordinatewise on
a tensor grid. -/
theorem chebyshevLobatto_eval_fold {n : ℕ} (hn : 0 < n) (j k : ℕ) :
    (T ℝ k).eval (Real.cos (j*Real.pi/n)) =
      (T ℝ (chebyshevLobattoFold n k)).eval (Real.cos (j*Real.pi/n)) := by
  rw [T_real_cos,T_real_cos]
  push_cast
  let r := k%(2*n)
  let m := k/(2*n)
  let θ := (j:ℝ)*Real.pi/n
  change Real.cos ((k:ℝ)*θ) = Real.cos ((min r (2*n-r):ℕ)*θ)
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : r < 2*n := Nat.mod_lt k (by omega)
  have hkm : r+(2*n)*m = k := Nat.mod_add_div k (2*n)
  have hPeriod : Real.cos ((k:ℝ)*θ) = Real.cos ((r:ℝ)*θ) := by
    have hc : (k:ℝ) = r+2*(n:ℝ)*m := by exact_mod_cast hkm.symm
    rw [hc,show ((r:ℝ)+2*n*m)*θ = r*θ+(m*j:ℕ)*(2*Real.pi) by
      dsimp only [θ]
      push_cast
      field_simp [hnR]]
    exact Real.cos_add_nat_mul_two_pi _ _
  rw [hPeriod]
  by_cases h : r ≤ 2*n-r
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega : 2*n-r ≤ r)]
    have he : (((2*n-r:ℕ):ℝ))*θ = -((r:ℝ)*θ)+j*(2*Real.pi) := by
      rw [Nat.cast_sub hr.le]
      dsimp only [θ]
      push_cast
      field_simp [hnR]
      ring
    rw [he,Real.cos_add_nat_mul_two_pi,Real.cos_neg]

end DufetelleMath.Analysis
