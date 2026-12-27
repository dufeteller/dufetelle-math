/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.FactorialMomentExponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Polynomial-exponential occupation moments and weights measurable before the window. -/

open MeasureTheory Finset
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.Probability

private theorem ennreal_tsum_mul_tsum_range (f g : ℕ → ℝ≥0∞) :
    (∑' n, f n) * (∑' n, g n) =
      ∑' n, ∑ k ∈ range (n+1), f k*g (n-k) := by
  simp_rw [← Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => f k*g l)]
  have hProd : (∑' n, f n) * (∑' n, g n) = ∑' p : ℕ × ℕ, f p.1 * g p.2 := by
    calc
      _ = ∑' n, ∑' m, f n*g m := by simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
      _ = _ := (ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => f p.1*g p.2)).symm
  rw [hProd,← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (fun p : ℕ × ℕ => f p.1*g p.2),
    ENNReal.tsum_sigma']
  simp only [HasAntidiagonal.sigmaAntidiagonalEquivProd_apply,tsum_fintype]
  apply tsum_congr
  intro n
  exact Finset.sum_attach (antidiagonal n) (fun p => f p.1*g p.2)

/-- The binomial-geometric series for a nonnegative extended-real
argument, written in the form used by exponential occupation budgets. -/
theorem ennreal_tsum_choose_geometric (r : ℝ≥0∞) (k : ℕ) :
    (∑' n, ((n+k).choose k : ℝ≥0∞)*r^n) = ((1-r)⁻¹)^(k+1) := by
  induction k with
  | zero => simp [Nat.choose_zero_right,ENNReal.tsum_geometric]
  | succ k ih =>
    rw [pow_succ,← ih,← ENNReal.tsum_geometric,ennreal_tsum_mul_tsum_range]
    apply tsum_congr
    intro n
    have he (i : ℕ) (hi : i ∈ range (n+1)) :
        ((i+k).choose k : ℝ≥0∞)*r^i*r^(n-i) = ((i+k).choose k : ℝ≥0∞)*r^n := by
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [sum_congr rfl he,← sum_mul,← Nat.cast_sum,Nat.sum_range_add_choose]
    congr 2

/-- Factorial occupation bounds control polynomially weighted
exponentials, with the exact geometric-series constant. The mass
factor permits application on every event of a conditioning sigma
algebra. -/
theorem lintegral_pow_exp_le_of_factorial_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Θ : Ω → ℝ≥0) (hΘ : Measurable Θ)
    (O c : ℝ≥0) (M : ℝ≥0∞)
    (hMom : ∀ n : ℕ, (∫⁻ w, (Θ w : ℝ≥0∞)^n ∂μ) ≤ M*(n.factorial:ℝ≥0∞)*(O:ℝ≥0∞)^n)
    (n : ℕ) :
    (∫⁻ w, (Θ w : ℝ≥0∞)^n * ENNReal.ofReal (Real.exp ((c:ℝ)*(Θ w:ℝ))) ∂μ) ≤
      M*(n.factorial:ℝ≥0∞)*(O:ℝ≥0∞)^n * ((1-(c:ℝ≥0∞)*(O:ℝ≥0∞))⁻¹)^(n+1) := by
  let C := fun k : ℕ => (k.factorial:ℝ≥0∞)⁻¹*(c:ℝ≥0∞)^k
  have hExp (w : Ω) :
      (Θ w:ℝ≥0∞)^n * ENNReal.ofReal (Real.exp ((c:ℝ)*(Θ w:ℝ))) =
        ∑' k, C k*(Θ w:ℝ≥0∞)^(k+n) := by
    rw [Real.exp_eq_exp_ℝ]
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((c:ℝ)*(Θ w:ℝ))
    simp only [smul_eq_mul] at h
    rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable,
      ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro k
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_natCast,ENNReal.ofReal_coe_nnreal,C,mul_pow,pow_add]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  simp_rw [hExp]
  have hm (k : ℕ) : Measurable (fun w => (Θ w:ℝ≥0∞)^(k+n)) :=
    hΘ.coe_nnreal_ennreal.pow_const _
  rw [lintegral_tsum (fun k => ((hm k).const_mul (C k)).aemeasurable)]
  simp_rw [lintegral_const_mul _ (hm _)]
  rw [← ennreal_tsum_choose_geometric,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  have hFac : (k.factorial : ℝ≥0∞) ≠ 0 := by positivity
  have hFac' : (k.factorial : ℝ≥0∞) ≠ ∞ := by simp
  have hBin : ((k+n).factorial : ℝ≥0∞) =
      ((k+n).choose n : ℝ≥0∞)*(n.factorial:ℝ≥0∞)*(k.factorial:ℝ≥0∞) := by
    exact_mod_cast (show (k+n).factorial = (k+n).choose n * n.factorial * k.factorial by
      rw [Nat.mul_right_comm, Nat.add_choose_mul_factorial_mul_factorial])
  calc
    _ ≤ C k * (M*((k+n).factorial:ℝ≥0∞)*(O:ℝ≥0∞)^(k+n)) :=
      mul_le_mul_of_nonneg_left (hMom (k+n)) zero_le
    _ = _ := by
      dsimp only [C]
      rw [hBin,pow_add,mul_pow]
      calc
        _ = ((k.factorial:ℝ≥0∞)⁻¹*(k.factorial:ℝ≥0∞)) *
            (M*(n.factorial:ℝ≥0∞)*(O:ℝ≥0∞)^n*
              (((k+n).choose n:ℝ≥0∞)*((c:ℝ≥0∞)^k*(O:ℝ≥0∞)^k))) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel hFac hFac',one_mul]

/-- Domination of weighted integrals on the conditioning events
extends to all nonnegative conditioning-measurable tests. The proof
compares the two trimmed measures. -/
theorem lintegral_mul_le_of_setLIntegral_le
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    {F Z : Ω → ℝ≥0∞} (hF : Measurable[m₀] F) (hZ : Measurable[m] Z)
    {C : ℝ≥0∞} (hC : ∀ s : Set Ω, MeasurableSet[m] s →
      (∫⁻ x in s, F x ∂μ) ≤ C*μ s) :
    (∫⁻ x, F x*Z x ∂μ) ≤ C * ∫⁻ x, Z x ∂μ := by
  let ν := μ.withDensity F
  have hν : ν.trim hm ≤ C • μ.trim hm := by
    apply Measure.le_iff.2
    intro s hs
    rw [Measure.smul_apply,trim_measurableSet_eq hm hs,trim_measurableSet_eq hm hs]
    change μ.withDensity F s ≤ _
    rw [withDensity_apply _ (hm s hs)]
    exact hC s hs
  calc
    _ = ∫⁻ x, Z x ∂ν := (lintegral_withDensity_eq_lintegral_mul μ hF (hZ.mono hm le_rfl)).symm
    _ = ∫⁻ x, Z x ∂ν.trim hm := (lintegral_trim hm hZ).symm
    _ ≤ ∫⁻ x, Z x ∂C • μ.trim hm := lintegral_mono' hν le_rfl
    _ = _ := by rw [lintegral_smul_measure,lintegral_trim hm hZ,smul_eq_mul]

/-- The exact occupation budget remains valid after multiplication by
any nonnegative weight measurable before the active window. The
factorial bounds are required on those conditioning events. -/
theorem lintegral_pow_exp_mul_preWindow_le
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    (Θ : Ω → ℝ≥0) (hΘ : Measurable[m₀] Θ) (O c : ℝ≥0)
    (hMom : ∀ (j : ℕ) (s : Set Ω), MeasurableSet[m] s →
      (∫⁻ w in s, (Θ w : ℝ≥0∞)^j ∂μ) ≤ μ s*(j.factorial:ℝ≥0∞)*(O:ℝ≥0∞)^j)
    (Z : Ω → ℝ≥0∞) (hZ : Measurable[m] Z) (n : ℕ) :
    (∫⁻ w, ((Θ w : ℝ≥0∞)^n * ENNReal.ofReal (Real.exp ((c:ℝ)*(Θ w:ℝ)))) * Z w ∂μ) ≤
      ((n.factorial:ℝ≥0∞)*(O:ℝ≥0∞)^n*((1-(c:ℝ≥0∞)*(O:ℝ≥0∞))⁻¹)^(n+1)) *
        ∫⁻ w, Z w ∂μ := by
  let F := fun w => (Θ w : ℝ≥0∞)^n * ENNReal.ofReal (Real.exp ((c:ℝ)*(Θ w:ℝ)))
  have hF : Measurable[m₀] F :=
    (hΘ.coe_nnreal_ennreal.pow_const _).mul
      (Real.continuous_exp.measurable.comp (hΘ.coe_nnreal_real.const_mul _)).ennreal_ofReal
  refine lintegral_mul_le_of_setLIntegral_le hm μ (F := F) hF hZ ?_
  intro s hs
  refine (lintegral_pow_exp_le_of_factorial_moment_bound (μ.restrict s) Θ hΘ O c (μ s)
    (fun j => hMom j s hs) n).trans_eq ?_
  ac_rfl

/-- A nonnegative finite sum of occupation monomials has the explicit
conditional mean bound obtained by evaluating each monomial budget. -/
theorem lintegral_poly_exp_le_of_factorial_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Θ : Ω → ℝ≥0) (hΘ : Measurable Θ)
    {ι : Type*} (I : Finset ι) (a : ι → ℝ≥0) (n : ι → ℕ) (rate : ι → ℝ≥0)
    (O : ℝ≥0) (M : ℝ≥0∞)
    (hMom : ∀ k : ℕ, (∫⁻ w, (Θ w : ℝ≥0∞)^k ∂μ) ≤ M*(k.factorial:ℝ≥0∞)*(O:ℝ≥0∞)^k)
    {P : Ω → ℝ≥0∞}
    (hP : ∀ᵐ w ∂μ, P w ≤ ∑ i ∈ I, (a i:ℝ≥0∞)*((Θ w:ℝ≥0∞)^(n i)*
      ENNReal.ofReal (Real.exp ((rate i:ℝ)*(Θ w:ℝ))))) :
    (∫⁻ w, P w ∂μ) ≤
      (∑ i ∈ I, (a i:ℝ≥0∞)*(n i).factorial*(O:ℝ≥0∞)^(n i)*
        ((1-(rate i:ℝ≥0∞)*(O:ℝ≥0∞))⁻¹)^(n i+1))*M := by
  let F := fun i w => (Θ w:ℝ≥0∞)^(n i)*ENNReal.ofReal (Real.exp ((rate i:ℝ)*(Θ w:ℝ)))
  have hF (i : ι) : Measurable (F i) :=
    (hΘ.coe_nnreal_ennreal.pow_const _).mul
      (Real.continuous_exp.measurable.comp (hΘ.coe_nnreal_real.const_mul _)).ennreal_ofReal
  refine (lintegral_mono_ae hP).trans ?_
  change (∫⁻ w, ∑ i ∈ I, (a i:ℝ≥0∞)*F i w ∂μ) ≤ _
  rw [lintegral_finsetSum _ (fun i _ => (hF i).const_mul _),sum_mul]
  apply sum_le_sum
  intro i _
  rw [lintegral_const_mul _ (hF i)]
  refine (mul_le_mul_of_nonneg_left
    (lintegral_pow_exp_le_of_factorial_moment_bound μ Θ hΘ O (rate i) M hMom (n i))
    (zero_le : 0 ≤ (a i : ℝ≥0∞))).trans_eq ?_
  ac_rfl

end DufetelleMath.Probability
