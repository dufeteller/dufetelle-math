/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TerminalSmileMultiplier

/-! Quantitative deterministic bounds for a weighted variance clock. -/

open MeasureTheory Set
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- On the positive calibration segment, a flux residual controls the
pointwise fixed-point residual with the stated lower denominator. -/
theorem weightedVarianceClock_fixedPoint_residual_le
    {u g M lower m : ℝ} (hl : 0 < lower) (hm : 0 < m)
    (hu : lower ≤ u) (hM : m ≤ M) (hg : lower^2*M ≤ g) :
    |u-Real.sqrt (g/M)| ≤ |u^2*M-g|/(2*lower*m) := by
  have hM₀ := hm.trans_le hM
  have hu₀ := hl.trans_le hu
  have hg₀ : 0 ≤ g := (mul_nonneg (sq_nonneg _) hM₀.le).trans hg
  have hG : 0 ≤ g/M := div_nonneg hg₀ hM₀.le
  let v := Real.sqrt (g/M)
  have hv : lower ≤ v := by
    rw [← Real.sqrt_sq hl.le]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hM₀).mpr hg)
  have hVsq : v^2 = g/M := Real.sq_sqrt hG
  have hDen : 0 < (u+v)*M := mul_pos (add_pos hu₀ (hl.trans_le hv)) hM₀
  have hFloor : 2*lower*m ≤ (u+v)*M := by
    exact mul_le_mul (show 2*lower ≤ u+v by linarith only [hu,hv]) hM hm.le
      (add_nonneg hu₀.le (hl.trans_le hv).le)
  have he : (u-v)*((u+v)*M) = u^2*M-g := by
    calc
      _ = u^2*M-v^2*M := by ring
      _ = _ := by rw [hVsq,div_mul_cancel₀ _ hM₀.ne']
  rw [← he,abs_mul,abs_of_pos hDen]
  apply (le_div_iff₀ (by positivity)).mpr
  exact mul_le_mul_of_nonneg_left hFloor (abs_nonneg _)

/-- A nonnegative occupied clock yields a strictly positive response
to the terminal reserved Gaussian. The lower bound is polynomial in
the clock and requires no positive exponential moment. -/
theorem weightedVarianceClock_gaussian_terminal_bounds
    (u v : ℝ → ℝ) {A C lower upper : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hl : 0 < lower)
    (hB : ∀ t ∈ Icc (0:ℝ) A, lower ≤ u t ∧ u t ≤ upper ∧ 0 ≤ v t ∧ v t ≤ C*(A-t))
    (hI : IntervalIntegrable (fun t => Real.exp (-v t)*u t) volume 0 A) :
    lower*Real.sqrt A/(1+C*A) ≤
      (∫ t in (0:ℝ)..A, Real.exp (-v t)*u t)/Real.sqrt A ∧
    (∫ t in (0:ℝ)..A, Real.exp (-v t)*u t)/Real.sqrt A ≤ upper*Real.sqrt A := by
  have hR := Real.sqrt_pos.mpr hA
  have hDen : 0 < 1+C*A := by positivity
  have hDecay :
      A/(1+C*A) ≤ ∫ t in (0:ℝ)..A, Real.exp (-(C*(A-t))) := by
    have he := intervalIntegral.integral_comp_sub_left (f := fun t => Real.exp (-(C*t)))
      (a := (0:ℝ)) (b := A) A
    simp only [sub_self,sub_zero] at he
    rw [he]
    have hEq : (∫ t in (0:ℝ)..A, Real.exp (-(C*t))) =
        if C = 0 then A else (1-Real.exp (-(C*A)))/C := by
      simpa only [one_pow,mul_one] using integral_smile_exponential C A 1
    rw [hEq]
    by_cases hc₀ : C = 0
    · simp [hc₀]
    · rw [ite_eq_right hc₀]
      have hC₀ := lt_of_le_of_ne hC (Ne.symm hc₀)
      have hp : 0 ≤ C*A := mul_nonneg hC hA.le
      have hExp : Real.exp (-(C*A)) ≤ 1/(1+C*A) := by
        rw [Real.exp_neg,← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by
          linarith only [Real.add_one_le_exp (C*A)])
      apply (le_div_iff₀ hC₀).mpr
      calc
        _ = 1-1/(1+C*A) := by field_simp [hDen.ne']; ring
        _ ≤ _ := sub_le_sub_left hExp 1
  have hI₀ : IntervalIntegrable (fun t : ℝ => lower*Real.exp (-(C*(A-t)))) volume 0 A :=
    (show Continuous (fun t : ℝ => lower*Real.exp (-(C*(A-t)))) by fun_prop).intervalIntegrable _ _
  have hL := intervalIntegral.integral_mono_on hA.le hI₀ hI (fun t ht => by
    have hBt := hB t ht
    exact mul_comm lower _ ▸ mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hBt.2.2.2))
      hBt.1 hl.le (Real.exp_nonneg _))
  have hU := intervalIntegral.integral_mono_on hA.le hI (intervalIntegrable_const (c := upper))
    (fun t ht => by
      have hBt := hB t ht
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hBt.2.2.1))
        hBt.2.1 (hl.le.trans hBt.1) zero_le_one).trans_eq (one_mul _))
  rw [intervalIntegral.integral_const_mul] at hL
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hU
  constructor
  · apply (le_div_iff₀ hR).mpr
    refine (show lower*Real.sqrt A/(1+C*A)*Real.sqrt A = lower*(A/(1+C*A)) from ?_).le.trans ?_
    · rw [show lower*Real.sqrt A/(1+C*A)*Real.sqrt A =
          lower*(Real.sqrt A*Real.sqrt A)/(1+C*A) by ring,
        Real.mul_self_sqrt hA.le,mul_div_assoc]
    · exact (mul_le_mul_of_nonneg_left hDecay hl.le).trans hL
  · apply (div_le_iff₀ hR).mpr
    refine hU.trans_eq ?_
    rw [mul_assoc,Real.mul_self_sqrt hA.le,mul_comm]

/-- Pointwise bounds on price speed and occupation keep the fixed-point
map inside the deterministic positive calibration segment. -/
theorem weightedVarianceClock_sqrt_bounds {g M gmin gmax mmin mmax : ℝ}
    (hg₀ : 0 < gmin) (hm₀ : 0 < mmin) (hg₁ : gmin ≤ g) (hg₂ : g ≤ gmax)
    (hm₁ : mmin ≤ M) (hm₂ : M ≤ mmax) :
    Real.sqrt (gmin/mmax) ≤ Real.sqrt (g/M) ∧
      Real.sqrt (g/M) ≤ Real.sqrt (gmax/mmin) := by
  have hM := hm₀.trans_le hm₁
  exact ⟨Real.sqrt_le_sqrt (div_le_div₀ (hg₀.trans_le hg₁).le hg₁ hM hm₂),
    Real.sqrt_le_sqrt (div_le_div₀ (hg₀.trans_le (hg₁.trans hg₂)).le hg₂ hm₀ hm₁)⟩

/-- A causal square-integral budget is small in an exponentially weighted
time norm. The factor `1 / sqrt (2 * rate)` is uniform over the horizon. -/
theorem weightedVarianceClock_causal_norm_le (k : ℝ → ℝ) {t rate D : ℝ}
    (ht : 0 ≤ t) (hrate : 0 < rate) (hD : 0 ≤ D)
    (hI : IntervalIntegrable (fun s => (k s)^2) volume 0 t)
    (hMax : ∀ s ∈ Icc 0 t, Real.exp (-rate*s)*|k s| ≤ D) :
    Real.exp (-rate*t)*Real.sqrt (∫ s in (0:ℝ)..t, (k s)^2) ≤ D/Real.sqrt (2*rate) := by
  have hrate₂ : 0 < 2*rate := by positivity
  have hR := Real.sqrt_pos.mpr hrate₂
  have hE : IntervalIntegrable (fun s : ℝ => D^2*Real.exp (2*rate*s)) volume 0 t :=
    (show Continuous (fun s : ℝ => D^2*Real.exp (2*rate*s)) by fun_prop).intervalIntegrable _ _
  have hPoint (s : ℝ) (hs : s ∈ Icc 0 t) : (k s)^2 ≤ D^2*Real.exp (2*rate*s) := by
    have H := hMax s hs
    have hK : |k s| ≤ D*Real.exp (rate*s) := by
      rw [neg_mul,Real.exp_neg,inv_mul_eq_div] at H
      exact (div_le_iff₀ (Real.exp_pos _)).mp H
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hK 2
    rw [sq_abs,mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat] at hSq
    simpa only [mul_assoc] using hSq
  have hExact : (∫ s in (0:ℝ)..t, Real.exp (2*rate*s)) =
      (Real.exp (2*rate*t)-1)/(2*rate) := by
    have he := integral_smile_exponential (-(2*rate)) t 1
    simp only [one_pow,mul_one,neg_mul,neg_neg,ite_eq_right (neg_ne_zero.mpr hrate₂.ne')] at he
    rw [he,div_neg]
    ring
  have hInt := intervalIntegral.integral_mono_on ht hI hE hPoint
  rw [intervalIntegral.integral_const_mul,hExact] at hInt
  have hNN : 0 ≤ ∫ s in (0:ℝ)..t, (k s)^2 :=
    intervalIntegral.integral_nonneg_of_forall ht (fun s => sq_nonneg _)
  have hExpSq : (Real.exp (-rate*t))^2 = Real.exp (-(2*rate*t)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hBound :
      (Real.exp (-rate*t)*Real.sqrt (∫ s in (0:ℝ)..t, (k s)^2))^2 ≤
        (D/Real.sqrt (2*rate))^2 := by
    rw [mul_pow,hExpSq,Real.sq_sqrt hNN,div_pow,Real.sq_sqrt hrate₂.le]
    refine (mul_le_mul_of_nonneg_left hInt (Real.exp_nonneg _)).trans ?_
    rw [show Real.exp (-(2*rate*t))*(D^2*((Real.exp (2*rate*t)-1)/(2*rate))) =
        (D^2/(2*rate))*(1-Real.exp (-(2*rate*t))) by
      rw [Real.exp_neg]
      field_simp [hrate₂.ne', (Real.exp_pos (2*rate*t)).ne'] ]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_nonneg _))
  exact nonneg_le_nonneg_of_sq_le_sq (div_nonneg hD hR.le)
    (by simpa only [pow_two] using hBound)

end DufetelleMath.MathematicalFinance
