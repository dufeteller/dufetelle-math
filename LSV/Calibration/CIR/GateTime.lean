/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GatePulse
import LSV.Calibration.CIR.Ramp

/-!
# Two endpoint cutoffs with a uniform variation estimate for the weighted time test
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open V5.Parabolic (Field)
open LogApprox (slab time price ht hx)
open Flux (radius radius_pos radius_le radius_limit)
namespace Gate
variable {ψ e : Field} {T c d K x t r : ℝ} {m n : ℕ}


open Plain (step step_smooth step_zero step_one)

def edge (T : ℝ) (n : ℕ) := T/4*radius n
def rise (m : ℕ) (r t : ℝ) := t^m*step r t
def fall (T r t : ℝ) := step r (T-t)
def mask (T r t : ℝ) := step r t*fall T r t
def weight (T : ℝ) (m : ℕ) (r t : ℝ) := rise m r t*fall T r t

theorem edge_pos (hT : 0 < T) (n : ℕ) : 0 < edge T n :=
  mul_pos (by positivity) (radius_pos n)

theorem edge_lt (hT : 0 < T) (n : ℕ) : edge T n < T-edge T n := by
  unfold edge
  nlinarith [radius_le n]

theorem rise_smooth (m : ℕ) (r : ℝ) : ContDiff ℝ ∞ (rise m r) :=
  (contDiff_id.pow m).mul (step_smooth r)

theorem fall_smooth (T r : ℝ) : ContDiff ℝ ∞ (fall T r) :=
  (step_smooth r).comp (contDiff_const.sub contDiff_id)

theorem weight_smooth (T : ℝ) (m : ℕ) (r : ℝ) : ContDiff ℝ ∞ (weight T m r) :=
  (rise_smooth m r).mul (fall_smooth T r)

theorem weight_eq (T : ℝ) (m : ℕ) (r t : ℝ) : weight T m r t = t^m*mask T r t :=
  mul_assoc ..

theorem weight_zero (hr : 0 < r) (ht : t ∉ Ioo r (T-r)) : weight T m r t = 0 := by
  by_cases h : t ≤ r
  · rw [weight_eq,mask,step_zero hr h,zero_mul,mul_zero]
  have hu : T-t ≤ r := by
    have := not_lt.mp (fun h' => ht ⟨lt_of_not_ge h,h'⟩)
    linarith
  rw [weight,fall,step_zero hr hu,mul_zero]

theorem mask_range (T r t : ℝ) : mask T r t ∈ Icc 0 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩

theorem mask_tendsto (ht : t ∈ Ioo 0 T) :
    Tendsto (fun n => mask T (edge T n) t) atTop (𝓝 1) := by
  have he : Tendsto (fun n => 2*edge T n) atTop (𝓝 0) := by
    simpa only [edge,mul_zero] using (radius_limit.const_mul (T/4)).const_mul 2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he.eventually (gt_mem_nhds ht.1),
    he.eventually (gt_mem_nhds (sub_pos.mpr ht.2))] with n hn hm
  have hp := edge_pos (ht.1.trans ht.2) n
  rw [mask,fall,step_one hp hn.le,step_one hp hm.le,one_mul]

theorem rise_bounds (hr : 0 < r) (ht : t ∈ Icc 0 T) (m : ℕ) :
    rise m r t ∈ Icc 0 (T^m) ∧ 0 ≤ deriv (rise m r) t := by
  have hh : Monotone (step r) := fun x y h =>
    smoothTransition.monotone (sub_le_sub (div_le_div_of_nonneg_right h hr.le) le_rfl)
  have he := ((hasDerivAt_pow m t).mul
    ((step_smooth r).differentiable (by simp) t).hasDerivAt).deriv
  have hp := ht.1
  have hs : 0 ≤ step r t := smoothTransition.nonneg _
  have hd := hh.deriv_nonneg (x := t)
  refine ⟨⟨mul_nonneg (pow_nonneg hp _) hs,
    (mul_le_of_le_one_right (pow_nonneg hp _) (smoothTransition.le_one _)).trans
      (pow_le_pow_left₀ hp ht.2 _)⟩,?_⟩
  unfold rise
  erw [he]
  positivity

theorem fall_slope (hr : 0 < r) : deriv (fall T r) t ≤ 0 := by
  have hh : Antitone (fall T r) := fun x y h =>
    smoothTransition.monotone (sub_le_sub (div_le_div_of_nonneg_right
      (sub_le_sub_left h _) hr.le) le_rfl)
  exact hh.deriv_nonpos


end Gate

end
end LSV.Calibration.CIR
