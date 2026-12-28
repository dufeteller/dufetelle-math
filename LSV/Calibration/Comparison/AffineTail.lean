/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # An unbounded affine multiplier on the positive factor line -/

open MeasureTheory Set
set_option autoImplicit false
namespace LSV.Calibration.Comparison.AffineTail

/-- On a finite interval keep the upper boundary term. S is a primitive
with derivative minus the difference of the two upper tails. -/
theorem primitive_gain {T K : ℝ} (ht : 0 ≤ T) (hk : 0 ≤ K)
    {S U : ℝ → ℝ} (ha : AbsolutelyContinuousOnInterval S 0 T)
    (hd : ∀ᵐ y ∂volume.restrict (Ioc 0 T), HasDerivAt S (-U y) y)
    (hi : IntegrableOn (fun y => (1+K*y)*U y*S y) (Ioc 0 T)) :
    S 0 ^ 2 - (1+K*T)*S T ^ 2 ≤ 2*(∫ y in Ioc 0 T, (1+K*y)*U y*S y) := by
  have hw : AbsolutelyContinuousOnInterval (fun y : ℝ => 1+K*y) 0 T := by
    have h : ContDiffOn ℝ 1 (fun y : ℝ => 1+K*y) (Icc 0 T) := by fun_prop
    obtain ⟨L,hL⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    rw [← uIcc_of_le ht] at hL
    exact hL.absolutelyContinuousOnInterval
  have hc := (hw.mul ha).mul ha
  have hh := hc.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht] at hh
  have hle := integral_mono_ae (hi.const_mul (-2 : ℝ)) hc.intervalIntegrable_deriv.1 (by
    filter_upwards [hd] with y hy
    have h := (((hasDerivAt_id' y).const_mul K).const_add 1)
    rw [((h.mul hy).mul hy).deriv]
    simp only [Pi.mul_apply]
    linarith [mul_nonneg hk (sq_nonneg (S y))])
  rw [hh,integral_const_mul] at hle
  simp only [Pi.mul_apply] at hle
  linarith

/-- Pointwise cost of the normalized-tail correction. -/
theorem tilted_cost {k K r : ℝ} (hk : 0 ≤ k) (hle : k ≤ K) (_hr : 0 < r)
    (y U H D : ℝ) (hy : 0 ≤ y) :
    4*r*(k*((1+K*y)*U*H)*D) ≤
      4*r^2*((1+K*y)*(1+k*y)*U^2) + k*K*D^2*H^2 := by
  have hn := hk.trans hle
  have h : 0 ≤ (1+K*y)*(K-k)*(2*r*U)^2 := by
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hle)) (sq_nonneg _)
  have hs := mul_nonneg hk (sq_nonneg (2*r*(1+K*y)*U-K*H*D))
  by_cases hz : K = 0
  · have hh : k = 0 := by linarith
    simp [hh,hz]
    positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hn (Ne.symm hz))
  linarith only [hs,h]

/-- The diagonal energy survives with factor 1-r under an L² bound on
the actual tilted tail. No upper bound on the multiplier is used. -/
theorem affine_reserve {T K k r : ℝ} (ht : 0 ≤ T) (hk : 0 ≤ k) (hle : k ≤ K)
    (hr : 0 < r) (hr' : r < 1)
    {S U H : ℝ → ℝ} (ha : AbsolutelyContinuousOnInterval S 0 T)
    (hd : ∀ᵐ y ∂volume.restrict (Ioc 0 T), HasDerivAt S (-U y) y)
    (hi : IntegrableOn (fun y => (1+K*y)*U y*S y) (Ioc 0 T))
    (he : IntegrableOn (fun y => (1+K*y)*(1+k*y)*U y^2) (Ioc 0 T))
    (hc : IntegrableOn (fun y => (1+K*y)*U y*H y) (Ioc 0 T))
    (hh : IntegrableOn (fun y => H y^2) (Ioc 0 T))
    (hm : K*(∫ y in Ioc 0 T, H y^2) ≤ 2*r) :
    0 < 1-r ∧
    (1-r)*(∫ y in Ioc 0 T, (1+K*y)*(1+k*y)*U y^2) ≤
      (∫ y in Ioc 0 T, (1+K*y)*(1+k*y)*U y^2) +
      k*(∫ y in Ioc 0 T, (1+K*y)*U y*S y) -
      k*(∫ y in Ioc 0 T, (1+K*y)*U y*H y)*S 0 +
      k/2*(1+K*T)*S T^2 := by
  have hp := primitive_gain ht (hk.trans hle) ha hd hi
  have hb := integral_mono_ae ((hc.const_mul k |>.mul_const (S 0)).const_mul (4*r))
    ((he.const_mul (4*r^2)).add (hh.const_mul (k*K*S 0^2))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact tilted_cost hk hle hr y (U y) (H y) (S 0) hy.1.le)
  simp only [Pi.add_apply] at hb
  rw [integral_add (he.const_mul _) (hh.const_mul _), integral_const_mul,
    integral_mul_const, integral_const_mul, integral_const_mul, integral_const_mul] at hb
  refine ⟨sub_pos.mpr hr', ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 4*r by positivity)
  linarith only [hb, mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*r*k by positivity),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ k*S 0^2 by positivity)]

end LSV.Calibration.Comparison.AffineTail
