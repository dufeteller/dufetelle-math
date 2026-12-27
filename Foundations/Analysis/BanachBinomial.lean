/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Units

/-! Analytic fractional powers based at the unit of a Banach algebra. -/

open scoped ENNReal NNReal Topology

namespace DufetelleMath.Analysis

section Inverse

variable {A : Type*} [NormedRing A] [CompleteSpace A]

open scoped Ring

/-- The inverse perturbation satisfies the bound `‖1‖ + 2` on the half-ball. -/
theorem isUnit_one_add_and_norm_inverse_le_of_half
    (x : A) (hx : ‖x‖ ≤ 1 / 2) :
    IsUnit (1 + x) ∧ ‖(1 + x)⁻¹ʳ‖ ≤ ‖(1 : A)‖ + 2 := by
  have h : ‖-x‖ < 1 := by rw [norm_neg]; linarith
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hle (n : ℕ) : ‖(-x) ^ (n + 1)‖ ≤ (1 / 2 : ℝ) ^ n :=
    (norm_pow_le' _ (Nat.succ_pos n)).trans <|
      (pow_le_pow_left₀ (norm_nonneg (-x)) (show ‖-x‖ ≤ (1 / 2 : ℝ) by simpa only [norm_neg] using hx) (n + 1)).trans <| by
        rw [pow_succ]
        exact mul_le_of_le_one_right (show 0 ≤ (1 / 2 : ℝ) ^ n by positivity) (by norm_num)
  have heg : Summable (fun n : ℕ => ‖(-x) ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeo
  have hb : ‖∑' n : ℕ, (-x) ^ (n + 1)‖ ≤ 2 := by
    refine (norm_tsum_le_tsum_norm heg).trans ((heg.tsum_le_tsum hle hgeo).trans_eq ?_)
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    norm_num
  rw [← sub_neg_eq_add, NormedRing.inverse_one_sub _ h]
  refine ⟨(Units.oneSub (-x) h).isUnit, ?_⟩
  change ‖∑' n : ℕ, (-x) ^ n‖ ≤ _
  have ee := (summable_geometric_of_norm_lt_one h).sum_add_tsum_nat_add 1
  rw [← ee, Finset.sum_range_one, pow_zero]
  exact (norm_add_le _ _).trans (add_le_add_right hb _)

end Inverse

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

section Series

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


/-- The constant coefficient and first derivative of the binomial sum
at zero are the unit and multiplication by the exponent. -/
theorem banachBinomialSeries_zero_and_hasFDerivAt (a : ℝ) (ha : |a| ≤ 1) :
    (banachBinomialSeries 𝕂 E a).sum 0 = 1 ∧
      HasFDerivAt (banachBinomialSeries 𝕂 E a).sum
        ((algebraMap ℝ 𝕂 a) • ContinuousLinearMap.id 𝕂 E) 0 := by
  have h := binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one 𝕂 E a ha
  constructor
  · have h0 := (h.coeff_zero (fun _ => (0 : E))).symm
    rw [banachBinomialSeries_eq_binomialSeries, binomialSeries_apply] at h0
    rw [banachBinomialSeries_eq_binomialSeries]
    simpa using h0
  · have h' := h.hasFPowerSeriesAt.hasFDerivAt
    convert h' using 1
    ext v
    rw [banachBinomialSeries_eq_binomialSeries]
    simp [binomialSeries_apply]

end Series

section ScalarEvaluation

open Filter

variable {𝕂 E : Type*} [RCLike 𝕂] [NormedRing E] [NormedAlgebra 𝕂 E] [CompleteSpace E]

/-- Scalar evaluation at a character is contractive even when the
renormalized norm of the unit is larger than one. -/
theorem norm_algHom_apply_le (φ : E →ₐ[𝕂] 𝕂) (x : E) : ‖φ x‖ ≤ ‖x‖ := by
  by_contra! h
  have hn : φ x ≠ 0 := norm_pos_iff.mp ((norm_nonneg x).trans_lt h)
  let c := (φ x)⁻¹
  have hc : ‖c • x‖ < 1 := by
    rw [norm_smul, show ‖c‖ = ‖φ x‖⁻¹ from norm_inv _, ← div_eq_inv_mul,
      div_lt_one (norm_pos_iff.mpr hn)]
    exact h
  have hu : IsUnit (1 - c • x) := (Units.oneSub (c • x) hc).isUnit
  have hφ : φ (1 - c • x) = 0 := by
    rw [map_sub, map_one, map_smul, smul_eq_mul]
    change 1 - (φ x)⁻¹ * φ x = 0
    rw [inv_mul_cancel₀ hn, sub_self]
  exact not_isUnit_zero (hφ ▸ hu.map φ)

/-- A scalar character commutes with the convergent binomial sum. -/
theorem algHom_banachBinomialSeries_sum (φ : E →ₐ[𝕂] 𝕂) (a : ℝ) (ha : |a| ≤ 1) (x : E)
    (hx : ‖x‖ < 1) :
    φ ((banachBinomialSeries 𝕂 E a).sum x) = (banachBinomialSeries 𝕂 𝕂 a).sum (φ x) := by
  let c (n : ℕ) := algebraMap ℝ 𝕂 (Ring.choose a n)
  let p := banachBinomialSeries 𝕂 E a
  let q := banachBinomialSeries 𝕂 𝕂 a
  have ex : x ∈ Metric.eball (0 : E) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    exact mem_ball_zero_iff.mpr hx
  have eh := (binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one 𝕂 E a ha).hasSum ex
  have eh' : HasSum (fun n => c n • x^n) (p.sum x) := by
    have ep (n : ℕ) : p n (fun _ => x) = c n • x^n := by
      unfold p banachBinomialSeries
      exact FormalMultilinearSeries.ofScalars_apply_eq _ x n
    change HasSum (fun n => p n (fun _ => x)) (0 + x |> p.sum) at eh
    simpa only [zero_add, ep] using eh
  have em := eh'.map φ.toContinuousLinearMap φ.toContinuousLinearMap.continuous
  have cm : HasSum (fun n => c n • (φ x)^n) (φ (p.sum x)) := by
    simpa only [AlgHom.coe_toContinuousLinearMap, Function.comp_def, map_smul, map_pow] using em
  exact cm.tsum_eq.symm.trans (FormalMultilinearSeries.ofScalars_sum_eq c (φ x)).symm

/-- On real evaluation, the algebraic branch is the scalar real power. -/
theorem realAlgHom_banachBinomialSeries_sum [NormedAlgebra ℝ E] (φ : E →ₐ[ℝ] ℝ)
    (a : ℝ) (ha : |a| ≤ 1) (x : E) (hx : ‖x‖ < 1) :
    φ ((banachBinomialSeries ℝ E a).sum x) = (1 + φ x : ℝ)^a := by
  rw [algHom_banachBinomialSeries_sum φ a ha x hx, banachBinomialSeries_eq_binomialSeries,
    Algebra.algebraMap_self_apply]
  have ey : φ x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    exact mem_ball_zero_iff.mpr ((norm_algHom_apply_le φ x).trans_lt hx)
  simpa only [zero_add] using (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).sum ey |>.symm

end ScalarEvaluation

end DufetelleMath.Analysis
