/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.RealizedSquaredReturnInequalities
import DufetelleMath.MathematicalFinance.PublishedSquaredReturnCalendar

/-! Certified squared-return prices from integrable variance processes. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory

namespace DufetelleMath.MathematicalFinance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The Bochner centering operator gives the standard deviation of its input. -/
theorem norm_realizedVarianceCenter (c : Lp ℝ 2 μ) :
    ‖realizedVarianceCenter c‖ = Real.sqrt (Var[fun x => c x; μ]) := by
  have h : ‖realizedVarianceCenter c‖ ^ 2 = Var[fun x => c x; μ] := by
    rw [realizedVarianceCenter_apply, ← real_inner_self_eq_norm_sq, L2.inner_def,
      variance_eq_integral (Lp.aestronglyMeasurable c).aemeasurable]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub c (Lp.const 2 μ (∫ x, c x ∂μ)),
      Lp.coeFn_const (p := 2) (μ := μ) (c := ∫ x, c x ∂μ)] with x hx hcx
    rw [hx, Pi.sub_apply, hcx, Real.inner_apply, pow_two, Function.const_apply]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The mean of an accumulated L² variance is the integral of its instantaneous means. -/
theorem integral_mean_accumulatedVariance {T : Type*} [MeasurableSpace T] {ν : Measure T}
    (c : T → Lp ℝ 2 μ) (hc : Integrable c ν) :
    (∫ x, (∫ t, c t ∂ν) x ∂μ) = ∫ t, (∫ x, c t x ∂μ) ∂ν := by
  let E : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (Lp.const 2 μ 1)
  have hE (f : Lp ℝ 2 μ) : E f = ∫ x, f x ∂μ := by
    change ⟪Lp.const 2 μ 1, f⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (c := (1 : ℝ))] with x hx
    rw [Real.inner_apply, hx, Function.const_apply, one_mul]
  simp_rw [← hE]
  exact (E.integral_comp_comm hc).symm

/-- An instantaneous relative variance bound yields the integrated
standard deviation budget used by the daily certificate. -/
theorem integral_stddev_le_of_relativeVariance {T : Type*} [MeasurableSpace T] {ν : Measure T}
    (c : T → Lp ℝ 2 μ) (hc : Integrable c ν) (a : T → ℝ) (ha : Integrable a ν)
    (ha₀ : 0 ≤ᵐ[ν] a) {v : ℝ}
    (hVar : ∀ᵐ t ∂ν, Var[fun x => c t x; μ] ≤ (a t)^2 * v) :
    (∫ t, Real.sqrt (Var[fun x => c t x; μ]) ∂ν) ≤ (∫ t, a t ∂ν) * Real.sqrt v := by
  have hc' : Integrable (fun t => Real.sqrt (Var[fun x => c t x; μ])) ν := by
    simp_rw [← norm_realizedVarianceCenter]
    exact (realizedVarianceCenter.integrable_comp hc).norm
  rw [← integral_mul_const]
  apply integral_mono_ae hc' (ha.mul_const _)
  filter_upwards [ha₀,hVar] with t hat ht
  change 0 ≤ a t at hat
  have h := Real.sqrt_le_sqrt ht
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hat] at h

/-- A daily budget gives exact rational price endpoints for a log return with
an L² martingale increment and a specified time-integrated variance process. -/
theorem SquaredReturnDailyBudget.interval_of_variance_process
    {T : Type*} [MeasurableSpace T] {ν : Measure T}
    (b : SquaredReturnDailyBudget) (hb : b.verify = true)
    (N : Lp ℝ 2 μ) (c : T → Lp ℝ 2 μ) (hc : Integrable c ν)
    (hN : ∫ x, N x ∂μ = 0) (hU : ‖N‖ ^ 2 = (b.meanVariance : ℝ))
    (hMean : (∫ t, (∫ x, c t x ∂μ) ∂ν) = (b.meanVariance : ℝ))
    (hDev : (∫ t, Real.sqrt (Var[fun x => c t x; μ]) ∂ν) ≤
      (b.meanVariance : ℝ) * Real.sqrt (b.dispersionSq : ℝ)) :
    let R := ∫ x, (N x - (∫ t, c t ∂ν) x / 2) ^ 2 ∂μ
    (b.midpoint : ℝ) - (b.radiusUpper : ℝ) ≤ R ∧
      R ≤ (b.midpoint : ℝ) + (b.radiusUpper : ℝ) := by
  let A := ∫ t, c t ∂ν
  let D := ‖realizedVarianceCenter A‖
  have hA := (integral_mean_accumulatedVariance c hc).trans hMean
  have hD : D ≤ (b.meanVariance : ℝ) * Real.sqrt (b.dispersionSq : ℝ) := by
    have h := norm_centered_integratedVariance_le c hc
    simp_rw [norm_realizedVarianceCenter] at h
    rw [show D = ‖realizedVarianceCenter A‖ from rfl, norm_realizedVarianceCenter]
    exact h.trans hDev
  have hDA : ‖A - Lp.const 2 μ (b.meanVariance : ℝ)‖ ≤ D := by
    rw [show D = ‖realizedVarianceCenter A‖ from rfl, realizedVarianceCenter_apply, hA]
  have hp := integral_sq_realizedReturn_envelope N A (b.meanVariance : ℝ) D hN hA hU hDA
  exact b.interval_of_verify hb (norm_nonneg _) hD hp.1 hp.2

/-- A verified grouped calendar prices the sum of its individual fixing returns.
The input uses a possibly different variance process in every fixing interval. -/
theorem verifySquaredReturnCalendar_sum_variance_process
    {T : Type*} [MeasurableSpace T] {n : ℕ}
    (b : Fin n → SquaredReturnBudgetBlock) (fixings : ℕ) (radius : ℚ)
    (hb : verifySquaredReturnCalendar b fixings radius = true)
    (ν : (i : Fin n) → Fin (b i).fixings → Measure T)
    (N : (i : Fin n) → Fin (b i).fixings → Lp ℝ 2 μ)
    (c : (i : Fin n) → Fin (b i).fixings → T → Lp ℝ 2 μ)
    (hc : ∀ i j, Integrable (c i j) (ν i j))
    (hN : ∀ i j, ∫ x, N i j x ∂μ = 0)
    (hU : ∀ i j, ‖N i j‖ ^ 2 = ((b i).daily.meanVariance : ℝ))
    (hMean : ∀ i j, (∫ t, (∫ x, c i j t x ∂μ) ∂(ν i j)) = ((b i).daily.meanVariance : ℝ))
    (hDev : ∀ i j, (∫ t, Real.sqrt (Var[fun x => c i j t x; μ]) ∂(ν i j)) ≤
      ((b i).daily.meanVariance : ℝ) * Real.sqrt ((b i).daily.dispersionSq : ℝ)) :
    let price := ∫ x, ∑ i, ∑ j, (N i j x - (∫ t, c i j t ∂(ν i j)) x / 2) ^ 2 ∂μ
    (squaredReturnCalendarMidpoint b : ℝ) - (radius : ℝ) ≤ price ∧
      price ≤ (squaredReturnCalendarMidpoint b : ℝ) + (radius : ℝ) := by
  let returns (i : Fin n) (j : Fin (b i).fixings) (x : Ω) :=
    (N i j x - (∫ t, c i j t ∂(ν i j)) x / 2) ^ 2
  have hInt (i : Fin n) (j : Fin (b i).fixings) : Integrable (returns i j) μ := by
    simpa only [returns, div_eq_mul_inv, Pi.sub_apply] using
      ((Lp.memLp (N i j)).sub ((Lp.memLp (∫ t, c i j t ∂(ν i j))).mul_const (2 : ℝ)⁻¹)).integrable_sq
  have h := of_decide_eq_true hb
  have hr : (squaredReturnCalendarRadius b : ℝ) ≤ (radius : ℝ) := by exact_mod_cast h.2.2
  have hp (i : Fin n) (j : Fin (b i).fixings) :=
    (b i).daily.interval_of_variance_process (h.1 i) (N i j) (c i j) (hc i j)
      (hN i j) (hU i j) (hMean i j) (hDev i j)
  dsimp only
  change _ ≤ (∫ x, ∑ i, ∑ j, returns i j x ∂μ) ∧ _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hInt _ j)]
  constructor
  · refine (sub_le_sub_left hr _).trans ?_
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => (hp i j).1
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sub,
      squaredReturnCalendarMidpoint, squaredReturnCalendarRadius, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_natCast, ← Finset.sum_sub_distrib] using hh
  · refine le_trans ?_ (add_le_add (le_refl (squaredReturnCalendarMidpoint b : ℝ)) hr)
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => (hp i j).2
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_add,
      squaredReturnCalendarMidpoint, squaredReturnCalendarRadius, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_natCast, ← Finset.sum_add_distrib] using hh

end DufetelleMath.MathematicalFinance
