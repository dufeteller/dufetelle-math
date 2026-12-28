/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Absolute continuity of vector-valued time primitives. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace DufetelleMath.Analysis

/-- The Bochner primitive of an interval-integrable vector field is
absolutely continuous. The primitive of its norm controls the increments. -/
theorem absolutelyContinuousOnInterval_vectorPrimitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) (w : ℝ → E) (hw : IntervalIntegrable w volume 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in 0..t, w s) 0 T := by
  let v (t : ℝ) := ∫ s in 0..t, w s
  let q (t : ℝ) := ∫ s in 0..t, ‖w s‖
  have hq : AbsolutelyContinuousOnInterval q 0 T :=
    hw.norm.absolutelyContinuousOnInterval_intervalIntegral (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
  have hdiff {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
      dist (v t) (v s) ≤ dist (q t) (q s) := by
    have hS : IntervalIntegrable w volume 0 s :=
      hw.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2)
    have hST : IntervalIntegrable w volume s t := hw.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le hT]
      exact Icc_subset_Icc hs.1 ht.2)
    have hv : v t-v s = ∫ r in s..t, w r := by
      exact sub_eq_of_eq_add ((intervalIntegral.integral_add_adjacent_intervals hS hST).symm.trans (add_comm _ _))
    have hq' : q t-q s = ∫ r in s..t, ‖w r‖ := by
      exact sub_eq_of_eq_add ((intervalIntegral.integral_add_adjacent_intervals hS.norm hST.norm).symm.trans (add_comm _ _))
    rw [dist_eq_norm, hv, dist_eq_norm, hq', Real.norm_of_nonneg
      (intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _)]
    exact intervalIntegral.norm_integral_le_integral_norm hst
  rw [absolutelyContinuousOnInterval_iff] at hq ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hq ε hε
  refine ⟨δ, hδ, fun E hE hLength => ?_⟩
  refine (Finset.sum_le_sum fun i hi => ?_).trans_lt (hδ' E hE hLength)
  have h₁ := (hE.1 i hi).1
  have h₂ := (hE.1 i hi).2
  rw [uIcc_of_le hT] at h₁ h₂
  rcases le_total (E.2 i).1 (E.2 i).2 with h | h
  · rw [dist_comm (v _), dist_comm (q _)]
    exact hdiff h₁ h₂ h
  · exact hdiff h₂ h₁ h

/-- The square of the norm of an absolutely continuous curve is
absolutely continuous on the same interval. -/
theorem absolutelyContinuousOnInterval_norm_sq {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {v : ℝ → E} (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖v t‖^2) a b := by
  have hl : LipschitzWith 1 (fun x : E => ‖x‖) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  have h : AbsolutelyContinuousOnInterval (fun t => ‖v t‖) a b := hl.comp_absolutelyContinuousOnInterval hv
  simpa only [pow_two, Pi.mul_def] using h.mul h

/-- The pivot energy of a Bochner primitive equals twice the time
integral of its pairing with the primitive derivative. -/
theorem integral_pivotPrimitive_energy {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} (hT : 0 ≤ T) (S : E →L[ℝ] H)
    (w : ℝ → E) (hw : IntervalIntegrable w volume 0 T) :
    let v (t : ℝ) := S (∫ s in 0..t, w s)
    ‖v T‖^2 = ∫ t in 0..T, 2*⟪v t, S (w t)⟫_ℝ := by
  intro v
  let Q (t : ℝ) := ‖v t‖^2
  have hv : AbsolutelyContinuousOnInterval v 0 T :=
    S.lipschitzWith.comp_absolutelyContinuousOnInterval (absolutelyContinuousOnInterval_vectorPrimitive hT w hw)
  have hQ : AbsolutelyContinuousOnInterval Q 0 T := absolutelyContinuousOnInterval_norm_sq hv
  have d0 : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  have hDeriv : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt Q (2*⟪v t, S (w t)⟫_ℝ) t := by
    filter_upwards [hw.ae_hasDerivAt_integral] with t ht htI
    have hv' : HasDerivAt v (S (w t)) t := S.hasFDerivAt.comp_hasDerivAt t (ht htI 0 d0)
    exact hv'.norm_sq
  have hEq : deriv Q =ᵐ[volume.restrict (uIoc 0 T)] fun t => 2*⟪v t, S (w t)⟫_ℝ := by
    filter_upwards [ae_restrict_of_ae hDeriv, ae_restrict_mem measurableSet_uIoc] with t ht htI
    exact (ht (uIoc_subset_uIcc htI)).deriv
  have h := hQ.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae_restrict hEq] at h
  simpa only [Q, v, intervalIntegral.integral_same, map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    sub_zero] using h.symm

end DufetelleMath.Analysis
