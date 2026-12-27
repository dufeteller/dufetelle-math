/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import LSV.StrongExistence.StoppedPriceContraction

/-!
# Smooth absolute values with curvature supported in a shrinking band
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace BandTest


def shape (x : ℝ) := x * (2*smoothTransition ((x+1)/2) - 1)
def test (ε x : ℝ) := ε * shape (x/ε)

theorem shape_smooth : ContDiff ℝ 3 shape :=
  contDiff_id.mul ((contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const)

theorem smooth (ε : ℝ) : ContDiff ℝ 3 (test ε) :=
  contDiff_const.mul (shape_smooth.comp (contDiff_id.div_const ε))

theorem left {x : ℝ} (h : x ≤ -1) : shape x = -x := by
  rw [shape,smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem right {x : ℝ} (h : 1 ≤ x) : shape x = x := by
  rw [shape,smoothTransition.one_of_one_le (by linarith)]
  ring

theorem exterior {x : ℝ} (h : 1 < |x|) : deriv (deriv shape) x = 0 := by
  rcases lt_abs.mp h with h|h
  · have he : shape =ᶠ[𝓝 x] id := (lt_mem_nhds h).mono fun _ hz => right hz.le
    rw [he.deriv.deriv_eq]
    simp
  have he : shape =ᶠ[𝓝 x] (fun y => -y) := by
    filter_upwards [gt_mem_nhds (show x < -1 by linarith)] with z hz
    exact left hz.le
  rw [he.deriv.deriv_eq]
  have h₁ : deriv (fun y : ℝ => -y) = fun _ => -1 := by funext y; simp
  rw [h₁]
  simp

theorem scale {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (deriv (test ε)) x = deriv (deriv shape) (x/ε) / ε := by
  have hp := shape_smooth.differentiable (by norm_num)
  have hp' := (shape_smooth.deriv' (n := 2)).differentiable (by norm_num)
  have hd : deriv (test ε) = fun y => deriv shape (y/ε) := by
    funext y
    have hh := (((hp (y/ε)).hasDerivAt.comp y ((hasDerivAt_id' y).div_const ε)).const_mul ε)
    exact hh.deriv.trans (by field_simp)
  rw [hd]
  refine ((hp' (x/ε)).hasDerivAt.comp x ((hasDerivAt_id' x).div_const ε)).deriv.trans ?_
  ring

theorem bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ x : ℝ,
      |deriv (deriv (test ε)) x| ≤ if |x| ≤ ε then C/ε else 0 := by
  have hc : Continuous (deriv (deriv shape)) :=
    (shape_smooth.deriv' (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (hc.abs.continuousOn : ContinuousOn _ (Icc (-1:ℝ) 1))
  refine ⟨max C 0,le_max_right _ _,fun ε hε x => ?_⟩
  rw [scale hε,abs_div,abs_of_pos hε]
  have hu : |x/ε| = |x|/ε := by rw [abs_div,abs_of_pos hε]
  split_ifs with h
  · exact div_le_div_of_nonneg_right ((hC ⟨x/ε,abs_le.mp
      (hu.trans_le ((div_le_one hε).2 h)),rfl⟩).trans (le_max_left _ _)) hε.le
  rw [exterior (show 1 < |x/ε| by rw [hu]; exact (one_lt_div hε).2 (lt_of_not_ge h)),
    abs_zero,zero_div]

theorem size {ε : ℝ} (hε : 0 < ε) (x : ℝ) : |test ε x| ≤ |x| := by
  rw [test,shape,abs_mul,abs_of_pos hε,abs_mul,abs_div,abs_of_pos hε,← mul_assoc,
    mul_div_cancel₀ _ hε.ne']
  apply mul_le_of_le_one_right (abs_nonneg _)
  have hu := smoothTransition.nonneg ((x/ε+1)/2)
  have hv := smoothTransition.le_one ((x/ε+1)/2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem outside {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : ε < |x|) : test ε x = |x| := by
  rcases lt_abs.mp hx with h|h
  · rw [test,right ((one_le_div hε).2 h.le),abs_of_pos (hε.trans h),mul_div_cancel₀ _ hε.ne']
  rw [test,left ((div_le_iff₀ hε).2 (by linarith)),abs_of_neg (by linarith),mul_neg,
    mul_div_cancel₀ _ hε.ne']

end BandTest

end
end LSV.Calibration.CIR
