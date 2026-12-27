/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Ramp
import LSV.Calibration.CIR.Compensation

/-!
# A smooth compensated cutoff from an explicit primitive
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace SmoothCut
variable {ν r y x : ℝ}


def τ (x : ℝ) := (1-x/3)*(1-Plain.step 1 x)
def shape (ν x : ℝ) := 1-τ x-x*deriv τ x/ν
def cut (ν r y : ℝ) := shape ν (y/r)

theorem smooth_τ : ContDiff ℝ ∞ τ :=
  (contDiff_const.sub (contDiff_id.div_const _)).mul (contDiff_const.sub (Plain.step_smooth _))

theorem smooth (ν : ℝ) : ContDiff ℝ ∞ (shape ν) :=
  (contDiff_const.sub smooth_τ).sub
    ((contDiff_id.mul (contDiff_infty_iff_deriv.mp smooth_τ).2).div_const _)

theorem smooth_cut (ν r : ℝ) : ContDiff ℝ ∞ (cut ν r) :=
  (smooth ν).comp (contDiff_id.div_const _)

theorem τ_zero (hx : 2 ≤ x) : τ x = 0 := by
  rw [τ,Plain.step_one one_pos (by linarith),sub_self,mul_zero]

theorem τ_bounds (hx : 0 ≤ x) : τ x ∈ Icc 0 1 := by
  rcases le_total 2 x with h|h
  · rw [τ_zero h]
    exact ⟨le_rfl,zero_le_one⟩
  have hh : Plain.step 1 x ∈ Icc 0 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  exact ⟨mul_nonneg (by linarith) (sub_nonneg.mpr hh.2),
    (mul_le_of_le_one_left (sub_nonneg.mpr hh.2) (by linarith)).trans (by linarith [hh.1])⟩

theorem τ_derivative (hx : x ≤ 2) : deriv τ x ≤ 0 := by
  have hm : Monotone (Plain.step 1) := fun a b hab =>
    smoothTransition.monotone (by simp only [div_one]; linarith)
  have hn := hm.deriv_nonneg (x := x)
  have hp : Plain.step 1 x ≤ 1 := smoothTransition.le_one _
  have hd := ((hasDerivAt_id' x).div_const 3).const_sub 1
  have he := ((Plain.step_smooth 1).differentiable (by simp) x).hasDerivAt.const_sub 1
  rw [show deriv τ x = _ from (hd.mul he).deriv]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

theorem near (hx : x < 1) : shape ν x = x/3 + x/3/ν := by
  have hh : τ =ᶠ[𝓝 x] fun z => 1-z/3 := by
    filter_upwards [gt_mem_nhds hx] with z hz
    rw [τ,Plain.step_zero one_pos (le_of_lt hz),sub_zero,mul_one]
  rw [shape,hh.eq_of_nhds,hh.deriv_eq,(((hasDerivAt_id' x).div_const 3).const_sub 1).deriv]
  ring

theorem far (ν : ℝ) (hx : 2 < x) : shape ν x = 1 := by
  have hh : τ =ᶠ[𝓝 x] fun _ => 0 :=
    (lt_mem_nhds hx).mono fun _ hz => τ_zero (le_of_lt hz)
  rw [shape,hh.eq_of_nhds,hh.deriv_eq,deriv_const]
  ring

theorem lower (hn : 0 < ν) (hx : 0 ≤ x) (hu : x ≤ 2) :
    x/3 ≤ shape ν x := by
  have hh : τ x ≤ 1-x/3 := mul_le_of_le_one_right (by linarith)
    (sub_le_self _ (smoothTransition.nonneg _))
  have hi := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx (τ_derivative hu)) hn.le
  unfold shape
  linarith

end SmoothCut
end
end LSV.Calibration.CIR
