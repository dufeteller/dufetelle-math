/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! A signed second-order enclosure along a finite calibration segment. -/

open Set MeasureTheory Filter Metric
open scoped Interval Topology NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Taylor's identity along a unit segment with its exact triangular weight. -/
theorem secondOrder_unit_segment_integral
    (f d e : ℝ → ℝ)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (hE : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt d (e t) t)
    (hInt : IntervalIntegrable e volume 0 1) :
    f 1 - f 0 - d 0 = ∫ t in (0:ℝ)..1, (1-t)*e t := by
  let w : ℝ → ℝ := fun t => 1-t
  have hW : Continuous w := continuous_const.sub continuous_id
  have hWC : ContinuousOn w (uIcc (0:ℝ) 1) := hW.continuousOn
  have hDC : ContinuousOn d (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hw (t : ℝ) (ht : t ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1)) :
      HasDerivAt w ((fun _ : ℝ => (-1:ℝ)) t) t :=
    HasDerivAt.const_sub 1 (hasDerivAt_id t)
  have he (t : ℝ) (ht : t ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1)) :
      HasDerivAt d (e t) t := by
    rw [min_eq_left zero_le_one,max_eq_right zero_le_one] at ht
    exact hE t (Ioo_subset_Icc_self ht)
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hWC hDC
    hw he (intervalIntegrable_const (c := (-1:ℝ))) hInt
  have hDiff : (∫ t in (0:ℝ)..1, d t) = f 1-f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hD t (by simpa only [uIcc_of_le zero_le_one] using ht))
      ((show ContinuousOn d (Icc (0:ℝ) 1) by
        simpa only [uIcc_of_le zero_le_one] using hDC).intervalIntegrable_of_Icc zero_le_one)
  change (∫ t in (0:ℝ)..1, w t*e t) =
    w 1*d 1-w 0*d 0-∫ t in (0:ℝ)..1, (-1:ℝ)*d t at hParts
  rw [intervalIntegral.integral_const_mul,hDiff] at hParts
  rw [hParts]
  dsimp only [w]
  ring

/-- Signed lower and upper bounds on the directional curvature integrate
to half their values in the Taylor remainder. Each bound may be a sum
of mixed contributions obtained by interval multiplication. -/
theorem secondOrder_unit_segment_mem_interval
    (f d e : ℝ → ℝ) {lo hi : ℝ}
    (hD : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (hE : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt d (e t) t)
    (hInt : IntervalIntegrable e volume 0 1)
    (hBounds : ∀ t ∈ Icc (0:ℝ) 1, e t ∈ Icc lo hi) :
    f 1-f 0-d 0 ∈ Icc (lo/2) (hi/2) := by
  rw [secondOrder_unit_segment_integral f d e hD hE hInt]
  have hw : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id
  have hWeighted : IntervalIntegrable (fun t : ℝ => (1-t)*e t) volume 0 1 :=
    hInt.continuousOn_mul hw.continuousOn
  have hFactor (k : ℝ) : (∫ t in (0:ℝ)..1, (1-t)*k) = k/2 := by
    have hId : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
      continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
      (intervalIntegrable_const (c := (1:ℝ))) hId,
      intervalIntegral.integral_const,integral_id]
    norm_num
    ring
  constructor
  · rw [← hFactor lo]
    exact intervalIntegral.integral_mono_on zero_le_one ((hw.mul continuous_const).intervalIntegrable _ _)
      hWeighted (fun t ht => mul_le_mul_of_nonneg_left (hBounds t ht).1 (sub_nonneg.mpr ht.2))
  · rw [← hFactor hi]
    exact intervalIntegral.integral_mono_on zero_le_one hWeighted
      ((hw.mul continuous_const).intervalIntegrable _ _)
      (fun t ht => mul_le_mul_of_nonneg_left (hBounds t ht).2 (sub_nonneg.mpr ht.2))

/-- If the summed signed interval products enclose each element of the
contracted Hessian, every mixed term contributes to the price interval. -/
theorem revaluation_mem_interval_of_hessian_cells {ι : Type*}
    (s : Finset ι) (p d : ℝ → ℝ) (H : ℝ → ι → ι → ℝ) (x : ι → ℝ)
    (lo hi : ι → ι → ℝ) (linear : ℝ) (hLinear : d 0 = linear)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt p (d t) t)
    (hE : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt d (∑ j ∈ s, ∑ k ∈ s, H t j k*x j*x k) t)
    (hI : IntervalIntegrable (fun t => ∑ j ∈ s, ∑ k ∈ s, H t j k*x j*x k) volume 0 1)
    (hCells : ∀ t ∈ Icc (0:ℝ) 1, ∀ j ∈ s, ∀ k ∈ s, H t j k*x j*x k ∈ Icc (lo j k) (hi j k)) :
    p 1-p 0 ∈ Icc (linear+(∑ j ∈ s, ∑ k ∈ s, lo j k)/2)
      (linear+(∑ j ∈ s, ∑ k ∈ s, hi j k)/2) := by
  have hB := secondOrder_unit_segment_mem_interval p d _ hD hE hI
    (fun t ht => ⟨Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => (hCells t ht j hj k hk).1,
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => (hCells t ht j hj k hk).2⟩)
  rw [hLinear] at hB
  exact ⟨by linarith only [hB.1],by linarith only [hB.2]⟩

/-- For a coordinate of the inverse-Jacobian-scaled market, the end
difference is the linear prediction and the initial slope is the actual
parameter change. A centered curvature bound gives its coordinate enclosure. -/
theorem parameter_component_mem_quadratic_interval
    (f d e : ℝ → ℝ) {v h C s : ℝ}
    (hQuote : f 1-f 0 = v) (hStep : d 0 = h)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (hE : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt d (e t) t)
    (hI : IntervalIntegrable e volume 0 1)
    (hB : ∀ t ∈ Icc (0:ℝ) 1, |e t| ≤ C*s^2) :
    h ∈ Icc (v-C*s^2/2) (v+C*s^2/2) := by
  have hRem := secondOrder_unit_segment_mem_interval f d e hD hE hI
    (fun t ht => abs_le.mp (hB t ht))
  rw [hQuote,hStep] at hRem
  exact ⟨by linarith only [hRem.2],by linarith only [hRem.1]⟩

/-- Two exact calibrations in the same contractive chart have parameter
distance bounded by the preconditioned quote difference over the margin. -/
theorem norm_calibrated_step_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : E → F) (B : F →L[ℝ] E) (s : Set E) {q : ℝ≥0} (hq : (q:ℝ) < 1)
    (hContract : LipschitzOnWith q (fun z => z-B (Q z)) s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖y-x‖ ≤ ‖B (Q y-Q x)‖ / (1-(q:ℝ)) := by
  have hN := hContract.dist_le_mul y hy x hx
  simp only [dist_eq_norm] at hN
  have he : y-x = (y-B (Q y)-(x-B (Q x)))+B (Q y-Q x) := by rw [map_sub]; abel
  have hT : ‖y-x‖ ≤ (q:ℝ)*‖y-x‖+‖B (Q y-Q x)‖ := by
    conv_lhs => rw [he]
    exact (norm_add_le _ _).trans (add_le_add_left hN _)
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  linarith only [hT]

/-- At a calibrated point the derivative of the compensated price
vanishes. The second derivative in quote coordinates therefore applies
the derivative of the inverse calibration to both Hessian arguments. -/
theorem hasFDerivAt_calibrated_price_gradient {X Q : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (x : Q → X) (P : X → ℝ) (l : Q →L[ℝ] ℝ)
    (Dx : Q → Q →L[ℝ] X) (DP : X → X →L[ℝ] ℝ) {q : Q}
    (Hx : Q →L[ℝ] (Q →L[ℝ] X)) (HP : X →L[ℝ] (X →L[ℝ] ℝ))
    (hx : ∀ᶠ y in 𝓝 q, HasFDerivAt x (Dx y) y)
    (hP : ∀ᶠ z in 𝓝 (x q), HasFDerivAt P (DP z) z)
    (hhx : HasFDerivAt Dx Hx q) (hhP : HasFDerivAt DP HP (x q))
    (hCancel : DP (x q) = 0) :
    HasFDerivAt (fun y => fderiv ℝ (fun w => P (x w)+l w) y)
      (((ContinuousLinearMap.compL ℝ Q X ℝ).flip (Dx q)).comp (HP.comp (Dx q))) q := by
  have hx₀ := hx.self_of_nhds
  have hEq : (fun y => fderiv ℝ (fun w => P (x w)+l w) y) =ᶠ[𝓝 q]
      fun y => (DP (x y)).comp (Dx y)+l := by
    filter_upwards [hx,hx₀.continuousAt.eventually hP] with y hy hPy
    exact ((hPy.comp y hy).add (l.hasFDerivAt (x := y))).fderiv
  have hComp := (hhP.comp q hx₀).clm_comp hhx
  have hDeriv := hComp.add_const l
  simp only [Function.comp_apply, hCancel,map_zero,ContinuousLinearMap.zero_comp,zero_add] at hDeriv
  exact hDeriv.congr_of_eventuallyEq hEq

end DufetelleMath.Analysis
