import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecificLimits.Normed

/-! Analytic fractional powers based at the unit of a Banach algebra. -/

open scoped ENNReal NNReal Topology

namespace DufetelleMath.Analysis

/-- The generalized binomial coefficients of an exponent of absolute
value at most one are bounded by one. -/
theorem abs_ring_choose_le_one_of_abs_le_one (a : ℝ) (ha : |a| ≤ 1) (n : ℕ) :
    |Ring.choose a n| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have er := Ring.choose_smul_choose a (Nat.le_succ n)
    rw [show (n.succ : ℕ) = n+1 from rfl, Nat.choose_succ_self_right,
      show n + 1 - n = 1 by omega, Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at er
    have e : ((n : ℝ)+1) * |Ring.choose a (n+1)| =
        |Ring.choose a n| * |a - (n : ℝ)| := by
      have hh := congrArg abs er
      have nn : (0 : ℝ) ≤ (n : ℝ)+1 := by positivity
      simpa only [abs_mul, abs_of_nonneg nn] using hh
    have hdiff : |a - (n : ℝ)| ≤ (n : ℝ)+1 := calc
      _ ≤ |a| + |(n : ℝ)| := abs_sub _ _
      _ ≤ 1 + (n : ℝ) := add_le_add ha (le_of_eq (abs_of_nonneg (by positivity)))
      _ = _ := add_comm _ _
    apply le_of_mul_le_mul_left ?_ (show 0 < (n : ℝ)+1 by positivity)
    rw [e, mul_one]
    exact (mul_le_mul_of_nonneg_right ih (abs_nonneg _)).trans (by simpa using hdiff)

variable (𝕂 : Type*) [RCLike 𝕂] (E : Type*) [NormedRing E] [NormedAlgebra 𝕂 E] [CompleteSpace E]

private noncomputable def binomialCoeff (a : ℝ) (n : ℕ) : 𝕂 :=
  algebraMap ℝ 𝕂 (Ring.choose a n)

private theorem norm_binomialCoeff_le_one (a : ℝ) (ha : |a| ≤ 1) (n : ℕ) :
    ‖binomialCoeff 𝕂 a n‖ ≤ 1 := by
  rw [binomialCoeff, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal]
  exact abs_ring_choose_le_one_of_abs_le_one a ha n

/-- The binomial series with real exponent in an algebra over ℝ or ℂ. -/
noncomputable def banachBinomialSeries (a : ℝ) : FormalMultilinearSeries 𝕂 E E :=
  FormalMultilinearSeries.ofScalars E (binomialCoeff 𝕂 a)

omit [CompleteSpace E] in
theorem banachBinomialSeries_eq_binomialSeries (a : ℝ) :
    banachBinomialSeries 𝕂 E a = binomialSeries E (algebraMap ℝ 𝕂 a) := by
  unfold banachBinomialSeries binomialSeries binomialCoeff
  congr 1
  funext n
  exact Ring.map_choose (algebraMap ℝ 𝕂) a n

/-- The sum of the binomial series in the Banach algebra has an
analytic expansion on the open unit ball for these exponents. -/
theorem binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one (a : ℝ) (ha : |a| ≤ 1) :
    HasFPowerSeriesOnBall (banachBinomialSeries 𝕂 E a).sum (banachBinomialSeries 𝕂 E a) 0 1 := by
  let p := banachBinomialSeries 𝕂 E a
  have hr : 1 ≤ p.radius := by
    refine p.le_radius_of_bound (r := 1) (max 1 ‖p 0‖) fun n => ?_
    change ‖p n‖ * (1 : ℝ)^n ≤ _
    simp only [one_pow, mul_one]
    by_cases hn : n = 0
    · subst n
      exact le_max_right _ _
    · have h : ‖p n‖ ≤ 1 := (FormalMultilinearSeries.ofScalars_norm_le E
        (binomialCoeff 𝕂 a) n (Nat.pos_iff_ne_zero.mpr hn)).trans
        (norm_binomialCoeff_le_one 𝕂 a ha n)
      exact h.trans (le_max_left _ _)
  exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)).mono zero_lt_one hr

/-- On the half ball, the binomial sum obeys the uniform `‖1‖ + 2`
bound used for the fractional powers in Section 5. -/
theorem norm_binomialSeries_sum_le_of_norm_le_half (a : ℝ) (ha : |a| ≤ 1) (x : E)
    (hx : ‖x‖ ≤ 1/2) : ‖(banachBinomialSeries 𝕂 E a).sum x‖ ≤ ‖(1 : E)‖ + 2 := by
  let p := banachBinomialSeries 𝕂 E a
  let f (n : ℕ) := binomialCoeff 𝕂 a n • x^n
  have hf : p.sum x = ∑' n, f n :=
    FormalMultilinearSeries.ofScalars_sum_eq (binomialCoeff 𝕂 a) x
  have hM (n : ℕ) : ‖f (n+1)‖ ≤ ((1 : ℝ)/2)^n := calc
    _ ≤ 1 * ‖x‖^(n+1) := by
      dsimp only [f]
      rw [norm_smul]
      exact mul_le_mul (norm_binomialCoeff_le_one 𝕂 a ha (n+1))
        (norm_pow_le' x (Nat.succ_pos n)) (norm_nonneg _) zero_le_one
    _ ≤ ((1 : ℝ)/2)^(n+1) := by rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hx _
    _ ≤ ((1 : ℝ)/2)^n := by rw [pow_succ]; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) n]
  have hsNorm : Summable (fun n => ‖f (n+1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hM hasSum_geometric_two.summable
  have hs : Summable (fun n => f (n+1)) := hsNorm.of_norm
  have hz : f 0 = (1 : E) := by simp [f,binomialCoeff]
  have hsum : (∑' n, f n) = f 0 + ∑' n, f (n+1) :=
    ((summable_nat_add_iff 1).mp hs).tsum_eq_zero_add
  rw [hf, hsum, hz]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [← tsum_geometric_two]
  exact (norm_tsum_le_tsum_norm hsNorm).trans (Summable.tsum_le_tsum hM hsNorm hasSum_geometric_two.summable)

omit [CompleteSpace E] in
private theorem summable_norm_binomialTerms (a : ℝ) (ha : |a| ≤ 1) (x : E) (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => ‖binomialCoeff 𝕂 a n • x^n‖) := by
  apply (summable_nat_add_iff 1).mp
  have hn := (hasSum_geometric_of_lt_one (norm_nonneg x) hx).summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ((summable_nat_add_iff 1).mpr hn)
  rw [norm_smul]
  exact (mul_le_mul (norm_binomialCoeff_le_one 𝕂 a ha (n+1)) (norm_pow_le' x (Nat.succ_pos n))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Addition of exponents for the absolutely convergent binomial
series in a complete normed algebra over ℝ or ℂ. -/
theorem binomialSeries_sum_mul (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x : E) (hx : ‖x‖ < 1) :
    (banachBinomialSeries 𝕂 E a).sum x * (banachBinomialSeries 𝕂 E b).sum x = (banachBinomialSeries 𝕂 E (a+b)).sum x := by
  change FormalMultilinearSeries.ofScalarsSum (binomialCoeff 𝕂 a) x *
    FormalMultilinearSeries.ofScalarsSum (binomialCoeff 𝕂 b) x =
    FormalMultilinearSeries.ofScalarsSum (binomialCoeff 𝕂 (a+b)) x
  simp only [FormalMultilinearSeries.ofScalars_sum_eq]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_binomialTerms 𝕂 E a ha x hx) (summable_norm_binomialTerms 𝕂 E b hb x hx)]
  apply tsum_congr fun n => ?_
  have hcoef : binomialCoeff 𝕂 (a+b) n =
      ∑ p ∈ Finset.antidiagonal n, binomialCoeff 𝕂 a p.1 * binomialCoeff 𝕂 b p.2 := by
    simp only [binomialCoeff, Ring.add_choose_eq _ (Commute.all a b), map_sum, map_mul]
  rw [hcoef, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hp]

/-- The binomial square root based at the unit squares to the perturbed
unit throughout the open unit ball. -/
theorem binomialSeries_half_sum_sq (x : E) (hx : ‖x‖ < 1) :
    (banachBinomialSeries 𝕂 E ((1 : ℝ)/2)).sum x ^ 2 = 1 + x := by
  rw [pow_two, binomialSeries_sum_mul 𝕂 E _ _ (by norm_num) (by norm_num) x hx]
  norm_num only [show (1 : ℝ)/2 + 1/2 = (1 : ℝ) by norm_num]
  change FormalMultilinearSeries.ofScalarsSum (binomialCoeff 𝕂 (1 : ℝ)) x = 1 + x
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  have z (n : ℕ) (hn : n ∉ Finset.range 2) : binomialCoeff 𝕂 (1 : ℝ) n • x^n = 0 := by
    have hn' : 1 < n := Nat.not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
    unfold binomialCoeff
    rw [← Nat.cast_one, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hn', Nat.cast_zero, map_zero, zero_smul]
  rw [tsum_eq_sum z, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [binomialCoeff]

/-- The series for exponent minus one half is inverse to the square
root based at the unit. -/
theorem binomialSeries_neg_half_mul_half (x : E) (hx : ‖x‖ < 1) :
    (banachBinomialSeries 𝕂 E (-(1 : ℝ)/2)).sum x * (banachBinomialSeries 𝕂 E ((1 : ℝ)/2)).sum x = 1 := by
  rw [binomialSeries_sum_mul 𝕂 E _ _ (by norm_num) (by norm_num) x hx]
  norm_num only [show -(1 : ℝ)/2 + 1/2 = (0 : ℝ) by norm_num]
  change FormalMultilinearSeries.ofScalarsSum (binomialCoeff 𝕂 (0 : ℝ)) x = 1
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  have z (n : ℕ) (hn : n ∉ Finset.range 1) : binomialCoeff 𝕂 (0 : ℝ) n • x^n = 0 := by
    have hn' : 0 < n := Nat.not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
    unfold binomialCoeff
    rw [← Nat.cast_zero, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hn', Nat.cast_zero, map_zero, zero_smul]
  rw [tsum_eq_sum z, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [binomialCoeff]


end DufetelleMath.Analysis
