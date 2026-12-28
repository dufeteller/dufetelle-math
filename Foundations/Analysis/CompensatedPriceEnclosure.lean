/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedTaylorInverse

/-! Error of compensated revaluation at an approximate calibrated parameter. -/

open Set MeasureTheory Metric
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- With a derivative growing from the calibrated reference at most
linearly, a price compensated by quote residuals has the stated
one-sided-in-distance quadratic error about an approximate root. -/
theorem abs_compensated_revaluation_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → ℝ) (Q : E → F) (l : F →L[ℝ] ℝ)
    (D : E → E →L[ℝ] ℝ) {x₀ x y : E} {H r η : ℝ} (hH : 0 ≤ H)
    (hx : x ∈ closedBall x₀ r) (hy : y ∈ closedBall x₀ r)
    (hη : ‖y-x‖ ≤ η)
    (hD : ∀ z ∈ closedBall x₀ r, HasFDerivAt (fun u => P u-l (Q u)) (D z) z)
    (hDC : ContinuousOn D (closedBall x₀ r))
    (hCentre : ∀ z ∈ closedBall x₀ r, ‖D z‖ ≤ H*‖z-x₀‖) :
    |P y-(P x+l (Q y-Q x))| ≤ H*(‖x-x₀‖+η/2)*η := by
  let Δ := y-x
  let z := fun t : ℝ => x+t • Δ
  let f := fun t : ℝ => P (z t)-l (Q (z t))
  let g := fun t : ℝ => D (z t) Δ
  have hZ (t : ℝ) (ht : t ∈ Icc 0 1) : z t ∈ closedBall x₀ r := by
    have hC := convex_closedBall x₀ r
    have hEq : z t = (1-t) • x+t • y := by
      dsimp only [z,Δ]
      rw [smul_sub,sub_smul,one_smul]
      abel
    rw [hEq]
    exact hC hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hzC : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have hG : ContinuousOn g (Icc (0:ℝ) 1) :=
    (hDC.comp hzC.continuousOn hZ).clm_apply continuousOn_const
  have hI : IntervalIntegrable g volume 0 1 := hG.intervalIntegrable_of_Icc zero_le_one
  have hFd (t : ℝ) (ht : t ∈ uIcc 0 1) : HasDerivAt f (g t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hPath : HasDerivAt z Δ t := by
      simpa only [id_eq,one_smul,z] using ((hasDerivAt_id t).smul_const Δ).const_add x
    exact (hD (z t) (hZ t ht)).comp_hasDerivAt t hPath
  have hErr : (∫ t in (0:ℝ)..1, g t) = P y-(P x+l (Q y-Q x)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hI]
    simp only [f,z,Δ,one_smul,add_sub_cancel,zero_smul,add_zero,map_sub]
    ring
  have hBound (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖g t‖ ≤ H*(‖x-x₀‖+t*η)*η := by
    have hDist : ‖z t-x₀‖ ≤ ‖x-x₀‖+t*η := by
      rw [show z t-x₀ = (x-x₀)+t • Δ by dsimp only [z]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hη ht.1) _
    calc
      _ ≤ ‖D (z t)‖*‖Δ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (H*‖z t-x₀‖)*‖Δ‖ := mul_le_mul_of_nonneg_right (hCentre _ (hZ t ht)) (norm_nonneg _)
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hDist hH) hη (norm_nonneg _)
        (mul_nonneg hH (add_nonneg (norm_nonneg _) (mul_nonneg ht.1 ((norm_nonneg _).trans hη))))
  calc
    _ = ‖∫ t in (0:ℝ)..1, g t‖ := by rw [hErr,Real.norm_eq_abs]
    _ ≤ ∫ t in (0:ℝ)..1, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0:ℝ)..1, H*(‖x-x₀‖+t*η)*η := by
      exact intervalIntegral.integral_mono_on zero_le_one hI.norm
        ((show Continuous (fun t : ℝ => H*(‖x-x₀‖+t*η)*η) by fun_prop).intervalIntegrable _ _) hBound
    _ = _ := by
      have hLinear : IntervalIntegrable (fun t : ℝ => t*η) volume 0 1 :=
        (continuous_id.mul continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const hLinear,intervalIntegral.integral_const,
        intervalIntegral.integral_mul_const,integral_id]
      norm_num
      ring_nf
      simp

end DufetelleMath.Analysis
