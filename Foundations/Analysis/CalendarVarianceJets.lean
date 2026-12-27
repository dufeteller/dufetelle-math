/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

private noncomputable def calendarRootCoeff (V : PowerSeries ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => c
  | n+1 => (PowerSeries.coeff (n+1) V -
    ∑ j : Fin n, calendarRootCoeff V c ((j : ℕ)+1) *
      calendarRootCoeff V c (n-(j : ℕ))) / (2*c)
termination_by n
decreasing_by all_goals have := j.isLt; omega

private theorem squareCoeff_succ (P : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff (n+1) (P^2) =
      2 * PowerSeries.constantCoeff P * PowerSeries.coeff (n+1) P +
        ∑ j : Fin n, PowerSeries.coeff ((j : ℕ)+1) P * PowerSeries.coeff (n-(j : ℕ)) P := by
  rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub,
    PowerSeries.coeff_zero_eq_constantCoeff]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => PowerSeries.coeff (j+1) P * PowerSeries.coeff (n-j) P) n]
  ring

/-- Positive initial variance determines a unique positive initial
leverage and then a unique formal leverage series. -/
theorem existsUnique_positive_calendarLeverageSeries (V : PowerSeries ℝ)
    (hV : 0 < PowerSeries.constantCoeff V) :
    ∃! P : PowerSeries ℝ, 0 < PowerSeries.constantCoeff P ∧ P^2 = V := by
  let c := Real.sqrt (PowerSeries.constantCoeff V)
  have hc : 0 < c := Real.sqrt_pos.mpr hV
  let P := PowerSeries.mk (calendarRootCoeff V c)
  have hP₀ : PowerSeries.constantCoeff P = c := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [P,calendarRootCoeff]
  have hSq : P^2 = V := by
    apply PowerSeries.ext
    intro k
    cases k with
    | zero =>
        simp only [PowerSeries.coeff_zero_eq_constantCoeff,map_pow,hP₀,c,Real.sq_sqrt hV.le]
    | succ n =>
        rw [squareCoeff_succ, hP₀]
        simp only [P,PowerSeries.coeff_mk]
        rw [calendarRootCoeff]
        rw [mul_div_cancel₀ _ (show 2*c ≠ 0 by positivity), sub_add_cancel]
  refine ⟨P,⟨hP₀.symm ▸ hc,hSq⟩,fun Q hQ => ?_⟩
  have hFact : (Q-P)*(Q+P) = 0 := by
    calc
      _ = Q^2-P^2 := by ring
      _ = 0 := by rw [hQ.2,hSq,sub_self]
  rcases mul_eq_zero.mp hFact with hEqual | hOpp
  · exact sub_eq_zero.mp hEqual
  · have hSum : PowerSeries.constantCoeff Q + PowerSeries.constantCoeff P = 0 := by
      simpa only [map_add,map_zero] using congrArg PowerSeries.constantCoeff hOpp
    rw [hP₀] at hSum
    exact ((add_pos hQ.1 hc).ne' hSum).elim

/-- The coefficients of the positive square root have the same
binomial triangular form in factorial coordinates. -/
theorem factorialJet_calendarLeverage_recursion (V P : PowerSeries ℝ)
    (hP : 0 < PowerSeries.constantCoeff P) (hSq : P^2 = V) (n : ℕ) :
    factorialJet P (n+1) =
      (factorialJet V (n+1) -
        ∑ j : Fin n, ((n+1).choose ((j : ℕ)+1) : ℝ) *
          factorialJet P ((j : ℕ)+1) * factorialJet P (n-(j : ℕ))) /
          (2*PowerSeries.constantCoeff P) := by
  have he := congrArg (fun f => factorialJet f (n+1)) hSq
  rw [pow_two, factorialJet_mul, Finset.sum_range_succ, Finset.sum_range_succ'] at he
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.sub_self, Nat.succ_sub_succ_eq_sub, factorialJet_zero] at he
  rw [Fin.sum_univ_eq_sum_range
    (fun j => ((n+1).choose (j+1) : ℝ) * factorialJet P (j+1) * factorialJet P (n-j)) n]
  apply (eq_div_iff (show 2*PowerSeries.constantCoeff P ≠ 0 by positivity)).mpr
  linarith only [he, show
    factorialJet P (n+1) * (2*PowerSeries.constantCoeff P) =
      PowerSeries.constantCoeff P * factorialJet P (n+1) +
        factorialJet P (n+1) * PowerSeries.constantCoeff P by ring]

/-- Combining the formal market quotient and the positive square
root gives a unique variance-leverage pair of jets. -/
theorem existsUnique_marketVariance_leverageSeries (A Q₀ Q₁ : PowerSeries ℝ)
    (hA : 0 < PowerSeries.constantCoeff A) (hQ₀ : 0 < PowerSeries.constantCoeff Q₀)
    (hQ₁ : 0 < PowerSeries.constantCoeff Q₁) :
    ∃! P : PowerSeries ℝ × PowerSeries ℝ,
      P.1*Q₁ = A*Q₀ ∧ 0 < PowerSeries.constantCoeff P.2 ∧ P.2^2 = P.1 := by
  obtain ⟨V, hV, hUniqueV⟩ := existsUnique_marketVarianceSeries A Q₀ Q₁ hQ₁.ne'
  obtain ⟨S, hS, hUniqueS⟩ := existsUnique_positive_calendarLeverageSeries V
    (marketVarianceSeries_constantCoeff_pos A Q₀ Q₁ V hA hQ₀ hQ₁ hV)
  refine ⟨(V,S), ⟨hV,hS⟩, fun P hP => Prod.ext ?_ ?_⟩
  · exact hUniqueV P.1 hP.1
  · exact hUniqueS P.2 ⟨hP.2.1, hP.2.2.trans (hUniqueV P.1 hP.1)⟩

end DufetelleMath.Analysis
