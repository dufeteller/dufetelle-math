/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.WeightedVarianceClock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Polynomial Gaussian response bounds in physical time. -/

open MeasureTheory Set
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The Gaussian response bounds hold in physical time after substituting
the cumulative independent clock, even if its speed has zeros. -/
theorem varianceClock_reservedGaussian_physical_time_bounds
    {q u v : ℝ → ℝ} (hq : Continuous q) (hu : Continuous u) (hv : Continuous v)
    {t C lo hi : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hq₀ : ∀ s ∈ Icc 0 t, 0 ≤ q s)
    (huBand : ∀ s ∈ Icc 0 t, lo ≤ u s ∧ u s ≤ hi)
    (hDamp : ∀ s ∈ Icc 0 t, 0 ≤ v s ∧ v s ≤ C*(∫ r in s..t,q r))
    (hA : 0 < ∫ s in (0 : ℝ)..t,q s) :
    let A := ∫ s in (0 : ℝ)..t,q s
    let J := (∫ s in (0 : ℝ)..t,Real.exp (-v s)*u s*q s)/Real.sqrt A
    lo*Real.sqrt A/(1+C*A) ≤ J ∧ J ≤ hi*Real.sqrt A := by
  intro A J
  let P := fun s : ℝ => ∫ r in (0 : ℝ)..s,q r
  let cut := fun s : ℝ => Real.exp (-(C*(A-s)))*lo
  have hPP (s : ℝ) : HasDerivAt P (q s) s :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hPC : Continuous P := continuous_iff_continuousAt.mpr (fun s => (hPP s).continuousAt)
  have hCut : Continuous cut := by dsimp only [cut]; fun_prop
  have hClock (s : ℝ) : A-P s = ∫ r in s..t,q r := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hq.intervalIntegrable 0 s) (hq.intervalIntegrable s t)
    change P s+(∫ r in s..t,q r) = A at h
    linarith only [h]
  have hCash (s : ℝ) (hs : s ∈ Icc 0 A) :
      lo ≤ lo ∧ lo ≤ hi ∧ 0 ≤ C*(A-s) ∧ C*(A-s) ≤ C*(A-s) :=
    ⟨le_rfl,hhi,mul_nonneg hC (sub_nonneg.mpr hs.2),le_rfl⟩
  have hLow := (weightedVarianceClock_gaussian_terminal_bounds (fun _ => lo) (fun s => C*(A-s))
    hA hC hlo hCash (hCut.intervalIntegrable 0 A)).1
  have hCV : (∫ s in (0 : ℝ)..t,cut (P s)*q s) = ∫ s in (0 : ℝ)..A,cut s := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := t)
      (fun s _ => hPP s) hq.continuousOn hCut
    simpa only [P,Function.comp_apply,intervalIntegral.integral_same] using h
  have hComp := ((hv.neg.rexp.mul hu).mul hq).intervalIntegrable (μ := volume) 0 t
  have hL : (∫ s in (0 : ℝ)..t,cut (P s)*q s) ≤
      ∫ s in (0 : ℝ)..t,Real.exp (-v s)*u s*q s := by
    apply intervalIntegral.integral_mono_on ht ((hCut.comp hPC).mul hq |>.intervalIntegrable 0 t) hComp
    intro s hs
    have hE : Real.exp (-(C*(A-P s))) ≤ Real.exp (-v s) :=
      Real.exp_le_exp.mpr (neg_le_neg (by rw [hClock]; exact (hDamp s hs).2))
    exact mul_le_mul_of_nonneg_right (mul_le_mul hE (huBand s hs).1 hlo.le (Real.exp_nonneg _)) (hq₀ s hs)
  rw [hCV] at hL
  have hHi : (∫ s in (0 : ℝ)..t,Real.exp (-v s)*u s*q s) ≤ hi*A := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht hComp ((continuous_const.mul hq).intervalIntegrable 0 t)
    intro s hs
    refine mul_le_mul_of_nonneg_right ?_ (hq₀ s hs)
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hDamp s hs).1))
      (huBand s hs).2 (hlo.le.trans (huBand s hs).1) zero_le_one).trans_eq (one_mul hi)
  have hRt := Real.sqrt_pos.2 hA
  refine ⟨hLow.trans (div_le_div_of_nonneg_right hL hRt.le),?_⟩
  apply (div_le_iff₀ hRt).mpr
  rw [mul_assoc,Real.mul_self_sqrt hA.le]
  exact hHi

end DufetelleMath.MathematicalFinance
