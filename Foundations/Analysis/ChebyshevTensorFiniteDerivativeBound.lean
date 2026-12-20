import Foundations.Analysis.ChebyshevLobattoTensorPolynomial

/-! Tight low-order Chebyshev bounds for the polynomial part of the Hessian certificate. -/

open Set Polynomial Polynomial.Chebyshev

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- The order-two weight uses the exact endpoint bound; all other orders
use the elementary power bound. In particular order zero is one. -/
noncomputable def chebyshevDerivativeSupWeight (i k : ℕ) : ℝ :=
  if i = 2 then ((k : ℝ)^4-(k : ℝ)^2)/3 else (k : ℝ)^(2*i)

/-- The interval bound is exact for each of the orders needed in a Hessian certificate. -/
theorem abs_chebyshevDerivativeMode_le_supWeight (i k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |chebyshevDerivativeMode i k x| ≤ chebyshevDerivativeSupWeight i k := by
  by_cases hi : i = 2
  · subst i
    rw [chebyshevDerivativeSupWeight,ite_eq_left rfl,← chebyshev_second_derivative_eval_one]
    exact abs_iterate_derivative_T_real_le (k : ℤ) 2 hx
  · rw [chebyshevDerivativeSupWeight,ite_eq_right hi]
    exact abs_chebyshev_iterate_derivative_le k i hx

/-- The coefficientwise contribution to the finite tensor Hessian uses
absolute values after the coefficient array has been formed. -/
theorem norm_chebyshevFiniteTensorDerivative_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (a : Fin (p+1) × Fin (p+1) → E) (i j : ℕ) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖∑ r : Fin (p+1) × Fin (p+1), (chebyshevDerivativeMode i r.1.val x*
      chebyshevDerivativeMode j r.2.val y) • a r‖ ≤
      ∑ r : Fin (p+1) × Fin (p+1),
        chebyshevDerivativeSupWeight i r.1.val*chebyshevDerivativeSupWeight j r.2.val*‖a r‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_smul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  have h₁ := abs_chebyshevDerivativeMode_le_supWeight i r.1.val hx
  have h₂ := abs_chebyshevDerivativeMode_le_supWeight j r.2.val hy
  have hU₀ := (abs_nonneg _).trans h₁
  exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (abs_nonneg _) hU₀) (norm_nonneg _)

/-- The compensating linear combination is formed before taking absolute
values of the folded coefficients, so the cancellation is retained. -/
theorem chebyshevLobattoTensorAliasedCoeff_sub_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℕ) (u v : ℕ × ℕ → E)
    (hu : Summable (fun k => ‖u k‖)) (hv : Summable (fun k => ‖v k‖))
    (c : ℝ) (r : Fin (p+1) × Fin (p+1)) :
    chebyshevLobattoTensorAliasedCoeff p (fun k => u k-c • v k) r =
      chebyshevLobattoTensorAliasedCoeff p u r-c • chebyshevLobattoTensorAliasedCoeff p v r := by
  let P (k : ℕ × ℕ) := chebyshevLobattoFold p k.1 = r.1.val ∧ chebyshevLobattoFold p k.2 = r.2.val
  let A (k : ℕ × ℕ) := if P k then u k else 0
  let B (k : ℕ × ℕ) := if P k then v k else 0
  have hA : Summable A := Summable.of_norm_bounded hu (fun k => by by_cases hk : P k <;> simp [A,hk])
  have hB : Summable B := Summable.of_norm_bounded hv (fun k => by by_cases hk : P k <;> simp [B,hk])
  have hEq (k : ℕ × ℕ) : (if P k then u k-c • v k else 0) = A k-c • B k := by
    by_cases hk : P k <;> simp [A,B,hk]
  change (∑' k, if P k then u k-c • v k else 0) = (∑' k, A k)-c • (∑' k, B k)
  simp_rw [hEq]
  rw [hA.tsum_sub (hB.const_smul c),(hB.tsum_const_smul c)]

end DufetelleMath.Analysis
