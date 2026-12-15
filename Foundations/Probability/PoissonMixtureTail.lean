import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! Exact safe truncation bound for the positive Poisson mixture of the CIR transition. -/

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- The nonnegative Poisson mass function used in the CIR mixture. -/
noncomputable def poissonMixtureWeight (rate : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-rate)*rate^n/(n.factorial:ℝ)

theorem poissonMixtureWeight_nonneg {rate : ℝ} (hrate : 0 ≤ rate) (n : ℕ) :
    0 ≤ poissonMixtureWeight rate n := by
  unfold poissonMixtureWeight
  positivity

theorem poissonMixtureWeight_succ (rate : ℝ) (n : ℕ) :
    poissonMixtureWeight rate (n+1) = poissonMixtureWeight rate n*(rate/(n+1)) := by
  rw [poissonMixtureWeight,poissonMixtureWeight,pow_succ,Nat.factorial_succ]
  push_cast
  field_simp [show (n.factorial:ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n,
    show (n:ℝ)+1 ≠ 0 by positivity]

/-- Beyond the first omitted index, every subsequent ratio is bounded
by the first ratio. The complete omitted probability is therefore
bounded by the geometric budget used in the CIR quantile search. -/
theorem poissonMixtureWeight_tail_le {rate : ℝ} (hrate : 0 ≤ rate) (N : ℕ)
    (hRatio : rate/(N+1) < 1) :
    (∑' n : ℕ, poissonMixtureWeight rate (N+n)) ≤
      poissonMixtureWeight rate N/(1-rate/(N+1)) := by
  let q := rate/((N:ℝ)+1)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hFirst : 0 ≤ poissonMixtureWeight rate N := poissonMixtureWeight_nonneg hrate _
  have hTerm (n : ℕ) : poissonMixtureWeight rate (N+n) ≤ poissonMixtureWeight rate N*q^n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [← Nat.add_assoc,poissonMixtureWeight_succ,pow_succ]
        have hRatio' : rate/((↑(N+n):ℝ)+1) ≤ q := by
          dsimp only [q]
          apply div_le_div_of_nonneg_left hrate (by positivity)
          simp only [Nat.cast_add]
          linarith only [Nat.cast_nonneg (α := ℝ) n]
        rw [← mul_assoc]
        exact mul_le_mul ih hRatio' (div_nonneg hrate (by positivity)) (by positivity)
  have hSum : Summable (fun n => poissonMixtureWeight rate N*q^n) :=
    (summable_geometric_of_lt_one hq hRatio).mul_left _
  have hTail : Summable (fun n => poissonMixtureWeight rate (N+n)) :=
    Summable.of_nonneg_of_le (fun n => poissonMixtureWeight_nonneg hrate _) hTerm hSum
  calc
    _ ≤ ∑' n : ℕ, poissonMixtureWeight rate N*q^n := hTail.tsum_le_tsum hTerm hSum
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hq hRatio,div_eq_mul_inv]

/-- Every component distribution takes values in `[0,1]`. Truncating the
mixture before index `N` gives a certified lower value and the explicit
Poisson tail supplies the upper value at the same argument. -/
theorem poissonMixture_cdf_mem_truncation {rate : ℝ} (hrate : 0 ≤ rate)
    (F : ℕ → ℝ) (hF : ∀ n, F n ∈ Set.Icc (0:ℝ) 1) (N : ℕ)
    (hRatio : rate/(N+1) < 1) :
    let headSum := ∑ n ∈ Finset.range N, poissonMixtureWeight rate n*F n
    (∑' n : ℕ, poissonMixtureWeight rate n*F n) ∈ Set.Icc headSum
      (headSum+poissonMixtureWeight rate N/(1-rate/(N+1))) := by
  have hW : Summable (poissonMixtureWeight rate) := by
    change Summable (fun n => Real.exp (-rate)*rate^n/(n.factorial:ℝ))
    simpa only [mul_div_assoc] using
      (Real.summable_pow_div_factorial rate).mul_left (Real.exp (-rate))
  have hNonneg (n : ℕ) : 0 ≤ poissonMixtureWeight rate n*F n :=
    mul_nonneg (poissonMixtureWeight_nonneg hrate n) (hF n).1
  have hBound (n : ℕ) : poissonMixtureWeight rate n*F n ≤ poissonMixtureWeight rate n :=
    mul_le_of_le_one_right (poissonMixtureWeight_nonneg hrate n) (hF n).2
  have hSum : Summable (fun n => poissonMixtureWeight rate n*F n) :=
    Summable.of_nonneg_of_le hNonneg hBound hW
  rw [← hSum.sum_add_tsum_nat_add N]
  have hTail : Summable (fun n => poissonMixtureWeight rate (N+n)*F (N+n)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).2 hSum
  have hTailW : Summable (fun n => poissonMixtureWeight rate (N+n)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).2 hW
  simp only [Set.mem_Icc]
  constructor
  · exact le_add_of_nonneg_right (tsum_nonneg (fun n => hNonneg (n+N)))
  · apply add_le_add_right
    simpa only [Nat.add_comm N] using
      (hTail.tsum_le_tsum (fun n => hBound (N+n)) hTailW).trans
        (poissonMixtureWeight_tail_le hrate N hRatio)

end DufetelleMath.Probability
