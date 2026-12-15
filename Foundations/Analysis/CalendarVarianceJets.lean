import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! Factorial coefficients for the finite calendar jet of the market variance. -/

open scoped BigOperators PowerSeries

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Taylor data expressed as derivatives rather than normalized series coefficients. -/
noncomputable def factorialJet {R : Type*} [Semiring R] (f : PowerSeries R) (n : ℕ) : R :=
  (n.factorial:R)*PowerSeries.coeff n f

theorem factorialJet_zero {R : Type*} [Semiring R] (f : PowerSeries R) :
    factorialJet f 0 = PowerSeries.constantCoeff f := by
  simp [factorialJet,PowerSeries.coeff_zero_eq_constantCoeff]

/-- Factorial coefficients obey precisely the binomial Leibniz rule. -/
theorem factorialJet_mul {R : Type*} [CommSemiring R] (f g : PowerSeries R) (n : ℕ) :
    factorialJet (f*g) n =
      ∑ j ∈ Finset.range (n+1), (n.choose j:R)*factorialJet f j*factorialJet g (n-j) := by
  rw [factorialJet,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hJn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have he : (n.choose j:R)*(j.factorial:R)*((n-j).factorial:R) = (n.factorial:R) := by
    simpa only [Nat.cast_mul] using congrArg (fun k : ℕ => (k:R))
      (Nat.choose_mul_factorial_mul_factorial hJn)
  dsimp only [factorialJet]
  rw [← he]
  ring

/-- Any finite or infinite list of derivatives is represented by the
formal series with the corresponding normalized coefficients. -/
noncomputable def seriesOfFactorialJet {R : Type*} [Field R] [CharZero R]
    (jet : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => jet n/(n.factorial:R)

theorem factorialJet_seriesOfFactorialJet {R : Type*} [Field R] [CharZero R]
    (jet : ℕ → R) (n : ℕ) : factorialJet (seriesOfFactorialJet jet) n = jet n := by
  rw [factorialJet,seriesOfFactorialJet,PowerSeries.coeff_mk,mul_comm,
    div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)]

/-- The formal variance matching equation has a unique solution whenever
the initial first fibre moment is nonzero. -/
theorem existsUnique_marketVarianceSeries {R : Type*} [Field R]
    (A Q₀ Q₁ : PowerSeries R) (h₁ : PowerSeries.constantCoeff Q₁ ≠ 0) :
    ∃! V : PowerSeries R, V*Q₁ = A*Q₀ := by
  have hInv := PowerSeries.mul_inv_cancel Q₁ h₁
  refine ⟨A*Q₀*Q₁⁻¹,?_,?_⟩
  · change (A*Q₀*Q₁⁻¹)*Q₁ = A*Q₀
    rw [mul_assoc (A*Q₀),PowerSeries.inv_mul_cancel Q₁ h₁,mul_one]
  · intro V hV
    calc
      V = V*(Q₁*Q₁⁻¹) := by rw [hInv,mul_one]
      _ = A*Q₀*Q₁⁻¹ := by rw [← mul_assoc,hV]

/-- The unique formal variance satisfies the triangular quotient
recurrence (48.2) in derivative coordinates at every order. -/
theorem factorialJet_marketVariance_recursion {R : Type*} [Field R]
    (A Q₀ Q₁ V : PowerSeries R) (h₁ : PowerSeries.constantCoeff Q₁ ≠ 0)
    (hMatch : V*Q₁ = A*Q₀) (n : ℕ) :
    factorialJet V n =
      ((∑ j ∈ Finset.range (n+1), (n.choose j:R)*factorialJet A j*factorialJet Q₀ (n-j))-
         (∑ j ∈ Finset.range n, (n.choose j:R)*factorialJet V j*factorialJet Q₁ (n-j))) /
        PowerSeries.constantCoeff Q₁ := by
  have he := congrArg (fun f => factorialJet f n) hMatch
  rw [factorialJet_mul, factorialJet_mul, Finset.sum_range_succ] at he
  simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,factorialJet_zero] at he
  apply (eq_div_iff h₁).mpr
  exact eq_sub_of_add_eq (by simpa only [add_comm] using he)

/-- Positive initial local variance and positive fibre masses give the
positive physical variance at the activation date. -/
theorem marketVarianceSeries_constantCoeff_pos (A Q₀ Q₁ V : PowerSeries ℝ)
    (hA : 0 < PowerSeries.constantCoeff A) (hQ₀ : 0 < PowerSeries.constantCoeff Q₀)
    (hQ₁ : 0 < PowerSeries.constantCoeff Q₁) (hMatch : V*Q₁ = A*Q₀) :
    0 < PowerSeries.constantCoeff V := by
  have he := congrArg PowerSeries.constantCoeff hMatch
  simp only [map_mul] at he
  rw [(eq_div_iff hQ₁.ne').mpr he]
  exact div_pos (mul_pos hA hQ₀) hQ₁

end DufetelleMath.Analysis
