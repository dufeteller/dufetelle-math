/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A countable two-point fibre law with all moments and an unbounded conditional cost. -/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace DufetelleMath.MathematicalFinance

private def fibreIndex (n : ℕ) : ℝ := (n : ℝ) + 1

/-- The order-`β` moment on a fibre which gives equal weight to the two
factor variances `exp (n+1)` and `exp (-(n+1))`. -/
noncomputable def symmetricFibreMoment (β : ℝ) (n : ℕ) : ℝ :=
  Real.cosh (β * fibreIndex n)

theorem symmetricFibreMoment_eq_average (β : ℝ) (n : ℕ) :
    symmetricFibreMoment β n =
      (Real.exp (β * ((n : ℝ)+1)) + Real.exp (-(β * ((n : ℝ)+1)))) / 2 := by
  simp only [symmetricFibreMoment, fibreIndex, Real.cosh_eq]

/-- The product of the direct and inverse moments is exactly the squared
hyperbolic cosine of the fibre index. -/
theorem symmetricFibreMoment_cost_eq (n : ℕ) :
    symmetricFibreMoment 1 n * symmetricFibreMoment (-1) n =
      Real.cosh ((n : ℝ)+1)^2 := by
  simp only [symmetricFibreMoment, fibreIndex, one_mul, neg_one_mul, Real.cosh_neg, pow_two]

private noncomputable def fibreWeight (n : ℕ) : ℝ := Real.exp (-(fibreIndex n)^2)

private theorem summable_fibreWeight_mul_moment (β : ℝ) :
    Summable (fun n => fibreWeight n * symmetricFibreMoment β n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (|β| + 1)
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_nat_add_iff N).mpr Real.summable_exp_neg_nat)
  · exact mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le
  · let x := fibreIndex (n+N)
    have hx : 0 ≤ x := by dsimp only [x,fibreIndex]; positivity
    have hlarge : |β|+1 ≤ x := by
      dsimp only [x,fibreIndex]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hβ : β*x ≤ |β| *x := mul_le_mul_of_nonneg_right (le_abs_self β) hx
    have hnβ : -(β*x) ≤ |β| *x := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le_abs β) hx
    have hm : symmetricFibreMoment β (n+N) ≤ Real.exp (|β| *x) := by
      change Real.cosh (β*x) ≤ _
      rw [Real.cosh_eq]
      linarith only [Real.exp_le_exp.mpr hβ, Real.exp_le_exp.mpr hnβ]
    calc
      _ ≤ Real.exp (-x^2) * Real.exp (|β| *x) :=
        mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
      _ = Real.exp (-(x^2) + |β| *x) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(n+N : ℕ)) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hlarge hx
        have he : ((n+N : ℕ) : ℝ) + 1 = x := rfl
        nlinarith only [hmul,he]

private theorem summable_fibreWeight : Summable fibreWeight := by
  simpa only [symmetricFibreMoment, zero_mul, Real.cosh_zero, mul_one] using
    summable_fibreWeight_mul_moment 0

private theorem fibreWeight_sum_pos : 0 < ∑' n, fibreWeight n :=
  summable_fibreWeight.tsum_pos (fun _ => Real.exp_nonneg _) 0 (Real.exp_pos _)

/-- The normalized mass of the fibre with index `n+1`. -/
noncomputable def gaussianFibreMass (n : ℕ) : ℝ :=
  fibreWeight n / ∑' j, fibreWeight j

theorem gaussianFibreMass_pos (n : ℕ) : 0 < gaussianFibreMass n :=
  div_pos (Real.exp_pos _) fibreWeight_sum_pos

theorem gaussianFibreMass_tsum : (∑' n, gaussianFibreMass n) = 1 := by
  simp only [gaussianFibreMass, tsum_div_const, div_self fibreWeight_sum_pos.ne']

theorem summable_gaussianFibreMass : Summable gaussianFibreMass := by
  change Summable (fun n => fibreWeight n / (∑' j, fibreWeight j))
  simpa only [div_eq_mul_inv] using
    summable_fibreWeight.mul_right ((∑' n, fibreWeight n)⁻¹)

/-- This normalized countable family has finite direct and inverse
moments at every real order. -/
theorem summable_gaussianFibreMass_mul_moment (β : ℝ) :
    Summable (fun n => gaussianFibreMass n * symmetricFibreMoment β n) := by
  simpa only [gaussianFibreMass, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (summable_fibreWeight_mul_moment β).mul_left ((∑' n, fibreWeight n)⁻¹)

/-- Every finite bound on the conditional moment product is exceeded
on a fibre of positive probability. -/
theorem gaussianFibreMass_moment_product_unbounded (B : ℝ) :
    ∃ n, 0 < gaussianFibreMass n ∧
      B < symmetricFibreMoment 1 n * symmetricFibreMoment (-1) n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(|B|+1))
  refine ⟨n,gaussianFibreMass_pos n,?_⟩
  rw [symmetricFibreMoment_cost_eq]
  let x := (n : ℝ)+1
  have hc : x / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    linarith only [Real.add_one_le_exp x, Real.exp_nonneg (-x)]
  have hc' : |B|+1 < Real.cosh x := (show |B|+1 < x/2 by dsimp only [x]; linarith).trans_le hc
  have hc₁ : 1 ≤ Real.cosh x := by linarith only [hc',abs_nonneg B]
  have hcs : Real.cosh x ≤ Real.cosh x ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left (Real.cosh_pos _).le hc₁
  linarith only [hc',hcs,le_abs_self B]

/-- The dyadic masses in the printed example leave even the first
direct moment infinite. -/
theorem not_summable_dyadicFibreMass_mul_first_moment :
    ¬ Summable (fun n : ℕ => (1/2 : ℝ)^(n+1) * symmetricFibreMoment 1 n) := by
  intro hs
  have hbase : (1 : ℝ) ≤ Real.exp 1 / 2 := by
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hbound (n : ℕ) : (1/2 : ℝ) ≤ (1/2 : ℝ)^(n+1) * symmetricFibreMoment 1 n := by
    have hx : Real.exp (fibreIndex n) / 2 ≤ symmetricFibreMoment 1 n := by
      rw [symmetricFibreMoment, one_mul, Real.cosh_eq]
      linarith [Real.exp_nonneg (-(fibreIndex n))]
    have hprod : 1 ≤ (1/2 : ℝ)^(n+1) * Real.exp (fibreIndex n) := by
      have he : fibreIndex n = ((n+1 : ℕ) : ℝ) * 1 := by simp [fibreIndex]
      rw [he, Real.exp_nat_mul, ← mul_pow]
      rw [show (1/2 : ℝ)*Real.exp 1 = Real.exp 1/2 by ring]
      exact one_le_pow₀ hbase
    exact (by linarith only [hprod] :
      (1/2 : ℝ) ≤ (1/2 : ℝ)^(n+1) * (Real.exp (fibreIndex n)/2)).trans
      (mul_le_mul_of_nonneg_left hx (by positivity))
  have hconst := Summable.of_nonneg_of_le (fun _ : ℕ => by norm_num : ∀ _ : ℕ, 0 ≤ (1/2 : ℝ)) hbound hs
  have hlimit : (1/2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst.tendsto_atTop_zero
  norm_num at hlimit

/-- A countable probability on the fibre index and a symmetric sign. -/
noncomputable def gaussianTwoPointFibreMeasure : Measure (ℕ × Bool) :=
  Measure.sum fun z : ℕ × Bool =>
    ENNReal.ofReal (gaussianFibreMass z.1 / 2) • Measure.dirac z

private theorem sum_bool {A : Type*} [AddCommMonoid A] (f : Bool → A) :
    Finset.univ.sum f = f false + f true := by
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide, Finset.sum_pair Bool.false_ne_true]

instance : IsProbabilityMeasure gaussianTwoPointFibreMeasure where
  measure_univ := by
    rw [gaussianTwoPointFibreMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [ENNReal.tsum_prod']
    have he (n : ℕ) : (∑' _ : Bool, ENNReal.ofReal (gaussianFibreMass n / 2)) =
        ENNReal.ofReal (gaussianFibreMass n) := by
      have hn : 0 ≤ gaussianFibreMass n / 2 := div_nonneg (gaussianFibreMass_pos n).le (by norm_num)
      rw [tsum_fintype, sum_bool]
      rw [← ENNReal.ofReal_add hn hn, add_halves]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (gaussianFibreMass_pos n).le)
      summable_gaussianFibreMass, gaussianFibreMass_tsum, ENNReal.ofReal_one]

/-- The two variance values on each fibre of the probability law. -/
noncomputable def gaussianTwoPointFibreVariance (z : ℕ × Bool) : ℝ :=
  if z.2 then Real.exp (fibreIndex z.1) else Real.exp (-(fibreIndex z.1))

/-- Every real power of the variance is integrable for the normalized
discrete law, including the direct and inverse powers. -/
theorem integrable_gaussianTwoPointFibreVariance_rpow (β : ℝ) :
    Integrable (fun z => gaussianTwoPointFibreVariance z ^ β) gaussianTwoPointFibreMeasure := by
  unfold gaussianTwoPointFibreMeasure
  apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  have hvar (z : ℕ × Bool) : 0 < gaussianTwoPointFibreVariance z := by
    unfold gaussianTwoPointFibreVariance
    split <;> exact Real.exp_pos _
  let f (z : ℕ × Bool) := gaussianFibreMass z.1 / 2 * gaussianTwoPointFibreVariance z ^ β
  have hmass (n : ℕ) : 0 ≤ gaussianFibreMass n / 2 := div_nonneg (gaussianFibreMass_pos n).le (by norm_num)
  have hf (z : ℕ × Bool) : 0 ≤ f z := mul_nonneg (hmass z.1) (Real.rpow_nonneg (hvar z).le _)
  have hs : Summable f := by
    apply (summable_prod_of_nonneg hf).mpr
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    have he (n : ℕ) : (∑' b : Bool, f (n,b)) = gaussianFibreMass n * symmetricFibreMoment β n := by
      rw [tsum_fintype, sum_bool, symmetricFibreMoment_eq_average]
      simp only [f, gaussianTwoPointFibreVariance, Bool.false_eq_true, ite_false, ite_true,
        ← Real.exp_mul, ← neg_mul, fibreIndex]
      ring_nf
    simp_rw [he]
    exact summable_gaussianFibreMass_mul_moment β
  have he (z : ℕ × Bool) : (ENNReal.ofReal (gaussianFibreMass z.1 / 2)).toReal *
      ‖gaussianTwoPointFibreVariance z ^ β‖ = f z := by
    dsimp only [f]
    rw [ENNReal.toReal_ofReal (hmass z.1), Real.norm_of_nonneg (Real.rpow_nonneg (hvar z).le _)]
  simpa only [he] using hs

/-- The two atoms in each fibre both receive half of its mass. -/
theorem gaussianTwoPointFibreMeasure_apply_singleton (z : ℕ × Bool) :
    gaussianTwoPointFibreMeasure {z} = ENNReal.ofReal (gaussianFibreMass z.1 / 2) := by
  rw [gaussianTwoPointFibreMeasure, Measure.sum_apply _ (MeasurableSet.singleton z)]
  rw [tsum_eq_single z]
  · simp
  · intro y hy
    simp [hy]

/-- The conditional moment product has no essential bound under the law
with all real power moments. -/
theorem gaussianTwoPointFibreMeasure_not_ae_bounded_moment_product (B : ℝ) :
    ¬ (∀ᵐ z ∂gaussianTwoPointFibreMeasure,
      symmetricFibreMoment 1 z.1 * symmetricFibreMoment (-1) z.1 ≤ B) := by
  intro h
  obtain ⟨n,hn,hB⟩ := gaussianFibreMass_moment_product_unbounded B
  let z : ℕ × Bool := (n,false)
  have hmass : 0 < gaussianTwoPointFibreMeasure {z} := by
    rw [gaussianTwoPointFibreMeasure_apply_singleton]
    exact ENNReal.ofReal_pos.mpr (half_pos hn)
  have hbound := ae_iff_of_countable.mp h z hmass.ne'
  exact (not_le_of_gt hB) hbound

end DufetelleMath.MathematicalFinance
