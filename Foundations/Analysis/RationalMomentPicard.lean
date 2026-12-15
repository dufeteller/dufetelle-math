import Foundations.Analysis.MomentPicardBudget
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.BigOperators.Fin

/-! Exact rational polynomial propagation for the finite moment truncation. -/

open MeasureTheory Polynomial
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The zero-at-zero primitive of a rational polynomial, obtained
by adding the integrated terms on its finite support. -/
noncomputable def rationalPolynomialPrimitive (p : ℚ[X]) : ℚ[X] :=
  ∑ n ∈ p.support, monomial (n+1) (p.coeff n/(n+1))

theorem derivative_rationalPolynomialPrimitive (p : ℚ[X]) :
    (rationalPolynomialPrimitive p).derivative = p := by
  rw [rationalPolynomialPrimitive,derivative_sum]
  conv_rhs => rw [← sum_monomial_eq p]
  apply Finset.sum_congr rfl
  intro n hn
  rw [derivative_monomial_succ,div_mul_cancel₀ _ (by positivity)]

theorem rationalPolynomialPrimitive_aeval_zero (p : ℚ[X]) :
    aeval (0:ℝ) (rationalPolynomialPrimitive p) = 0 := by
  rw [rationalPolynomialPrimitive,map_sum]
  apply Finset.sum_eq_zero
  intro n hn
  simp [aeval_monomial]

/-- Evaluating the exact polynomial primitive gives the real integral. -/
theorem rationalPolynomialPrimitive_aeval (p : ℚ[X]) (t : ℝ) :
    aeval t (rationalPolynomialPrimitive p) = ∫ v in (0:ℝ)..t, aeval v p := by
  have hd (v : ℝ) : HasDerivAt (fun z : ℝ => aeval z (rationalPolynomialPrimitive p))
      (aeval v p) v := by
    simpa only [derivative_rationalPolynomialPrimitive] using
      (rationalPolynomialPrimitive p).hasDerivAt_aeval v
  have hC : Continuous (fun v : ℝ => aeval v p) := p.continuous_aeval
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (hC.intervalIntegrable _ _),
    rationalPolynomialPrimitive_aeval_zero,sub_zero]

/-- Exact rational polynomial Picard iteration of the time-varying
moment matrix on a normalized time band. -/
noncomputable def rationalMomentPicard {ι : Type*} [Fintype ι]
    (matrix : ι → ι → ℚ[X]) (H : ℚ) (initial : ι → ℚ) : ℕ → ι → ℚ[X]
  | 0, _ => 0
  | n+1, i => C (initial i) + C H *
      rationalPolynomialPrimitive (∑ j, matrix i j * rationalMomentPicard matrix H initial n j)

/-- The rational implementation evaluates to the analysis-level
Picard iterates, so the finite ordered-integral theorem applies. -/
theorem rationalMomentPicard_aeval {ι : Type*} [Fintype ι]
    (matrix : ι → ι → ℚ[X]) (H : ℚ) (initial : ι → ℚ) (n : ℕ) (i : ι) (t : ℝ) :
    aeval t (rationalMomentPicard matrix H initial n i) =
      momentPicard (fun v a b => (aeval v (matrix a b)) • ContinuousLinearMap.id ℝ ℝ)
        (H:ℝ) (fun j => (initial j:ℝ)) n i t := by
  induction n generalizing i t with
  | zero => simp [rationalMomentPicard,momentPicard]
  | succ n ih =>
      rw [rationalMomentPicard,momentPicard,map_add,map_mul,aeval_C,aeval_C,
        rationalPolynomialPrimitive_aeval]
      congr 2
      apply intervalIntegral.integral_congr
      intro v hv
      simp only [map_sum,map_mul,ih,smul_apply,ContinuousLinearMap.id_apply,
        smul_eq_mul]

/-- The coefficient-vector primitive uses only exact rational division
by positive integers. It is executable independently of polynomial
representations with classical support. -/
def primitiveCoefficients {d : ℕ} (p : Fin d → ℚ) : Fin (d+1) → ℚ :=
  Fin.cases 0 fun i => p i/(i.val+1)

def evalRationalCoefficients {d : ℕ} (p : Fin d → ℚ) (t : ℚ) : ℚ :=
  ∑ i, p i*t^i.val

/-- The evaluated coefficient-vector primitive matches the integrated
real polynomial with the original coefficients. -/
theorem primitiveCoefficients_integral_eq {d : ℕ} (p : Fin d → ℚ) (t : ℝ) :
    (∑ i : Fin (d+1), (primitiveCoefficients p i:ℝ)*t^i.val) =
      ∫ v in (0:ℝ)..t, ∑ i : Fin d, (p i:ℝ)*v^i.val := by
  rw [Fin.sum_univ_succ,intervalIntegral.integral_finsetSum]
  · simp only [primitiveCoefficients,Fin.cases_zero,Fin.cases_succ,Rat.cast_zero,
      zero_mul,zero_add,Fin.val_succ,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    ring
  · intro i hi
    exact ((continuous_const (y := (p i:ℝ))).mul (continuous_id.pow i.val)).intervalIntegrable _ _

end DufetelleMath.Analysis
