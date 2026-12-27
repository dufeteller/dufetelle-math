/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevBernsteinEllipse

/-! Inclusion of a scaled Bernstein ellipse in the analytic volatility disk. -/

open Metric Set

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The outer ellipse radius controls the Joukowski image of the entire
closed annulus between the unit circle and the outer contour. -/
theorem norm_bernsteinEllipsePoint_le_of_mem_annulus {β : ℝ} {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) β \ ball 0 1) :
    ‖bernsteinEllipsePoint w‖ ≤ (β+β⁻¹)/2 := by
  have hwUpper : ‖w‖ ≤ β := by simpa only [mem_closedBall,dist_zero_right] using hw.1
  have hwLower : 1 ≤ ‖w‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hw.2
  have hβ : 0 < β := zero_lt_one.trans_le (hwLower.trans hwUpper)
  have hw₀ : 0 < ‖w‖ := zero_lt_one.trans_le hwLower
  have hInv : (β*‖w‖)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact one_le_mul_of_one_le_of_one_le (hwLower.trans hwUpper) hwLower
  have hMul : 0 ≤ (β-‖w‖)*(1-(β*‖w‖)⁻¹) := mul_nonneg (sub_nonneg.mpr hwUpper) (sub_nonneg.mpr hInv)
  have hArg : ‖w‖+‖w‖⁻¹ ≤ β+β⁻¹ := by
    have he : (β-‖w‖)*(1-(β*‖w‖)⁻¹) = β+β⁻¹-(‖w‖+‖w‖⁻¹) := by
      field_simp [hβ.ne',hw₀.ne']
      <;> ring
    rwa [he,sub_nonneg] at hMul
  rw [bernsteinEllipsePoint,norm_div,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (by simpa only [norm_inv] using hArg)) (by norm_num)

/-- The published radius condition places both scaled ellipses strictly
inside the disk used for the analytic price. -/
theorem bernsteinEllipsePoint_image_subset_scaled_disk {β d R : ℝ} (hd : 0 < d)
    (hFit : d*((β+β⁻¹)/2) < R) :
    bernsteinEllipsePoint '' (closedBall (0 : ℂ) β \ ball 0 1) ⊆ ball (0 : ℂ) (R/d) := by
  rintro z ⟨w,hw,rfl⟩
  simp only [mem_ball,dist_zero_right]
  exact (norm_bernsteinEllipsePoint_le_of_mem_annulus hw).trans_lt ((lt_div_iff₀ hd).mpr (by rwa [mul_comm]))

end DufetelleMath.Analysis
