/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.OverlapCost
import LSV.Calibration.CIR.LineSlide

/-!
# Local variation away from zero under either Fisher estimate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


def slopeBound (P : Parameters) (m : Mode) (r : ℝ) :=
  1+|P.ν-1|/r+(r*m.w r)⁻¹

theorem slopeBound_pos (P : Parameters) (m : Mode) {r : ℝ} (hr : 0 < r) :
    0 < slopeBound P m r := by
  have := (m.bounds hr).1
  unfold slopeBound
  positivity

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (w : Inputs ι) (B : Barrier A.P A.U)

def verticalSlope (y : ℝ) :=
  (A.slice w).u y * ((A.P.ν-1)/y + A.g w B y)

def verticalBudget :=
  (Ioi (0:ℝ)).indicator (fun y => (A.slice w).u y * (1+A.fisher w B y))

theorem verticalBudget_nonneg (y : ℝ) : 0 ≤ A.verticalBudget w B y := by
  refine indicator_nonneg (fun z hz => ?_) _
  have hp := (A.slice w).u_pos hz
  have hw := (A.U.mode.bounds hz).1
  change 0 < z at hz
  unfold fisher
  positivity

theorem vertical_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt (A.slice w).u (A.verticalSlope w B y) y := by
  have hd := (A.flux_dy w B hy).div (hasDerivAt_id' y) hy.ne'
  have he : (A.slice w).u =ᶠ[𝓝 y] (fun z => z*(A.slice w).u z) / (fun z => z) := by
    filter_upwards [lt_mem_nhds hy] with z hz
    exact (mul_div_cancel_left₀ _ (ne_of_gt hz)).symm
  convert hd.congr_of_eventuallyEq he using 1
  unfold verticalSlope
  field_simp
  ring

theorem vertical_slope_bound {r y : ℝ} (hr : 0 < r) (hy : r ≤ y) :
    |A.verticalSlope w B y| ≤ slopeBound A.P A.U.mode r*A.verticalBudget w B y := by
  have hp := hr.trans_le hy
  have hw := (A.U.mode.bounds hr).1
  have hu := (A.slice w).u_pos hp
  have hm := A.U.mode.monotone hr hy
  have hh : r*A.U.mode.w r ≤ y*A.U.mode.w y := by gcongr
  have hg : (A.g w B y)^2 ≤ (r*A.U.mode.w r)⁻¹ * A.fisher w B y := by
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have hf : 0 ≤ A.fisher w B y := mul_nonneg
    (mul_pos hp (hw.trans_le hm)).le (sq_nonneg _)
  rw [verticalSlope,abs_mul,abs_of_pos hu,verticalBudget,indicator_of_mem
    (show y ∈ Ioi (0:ℝ) from hp),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hu.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hp]
  have h₁ := div_le_div_of_nonneg_left (abs_nonneg (A.P.ν-1)) hr hy
  have h₂ : |A.g w B y| ≤ 1 + (A.g w B y)^2 := by
    nlinarith [sq_abs (A.g w B y),sq_nonneg (|A.g w B y|-1)]
  have h₃ : 0 < (r*A.U.mode.w r)⁻¹ := by positivity
  unfold slopeBound
  nlinarith only [h₁,h₂,hg,h₃,mul_nonneg (show 0 ≤ 1+|A.P.ν-1|/r by positivity) hf]

variable (hp : B.Polynomial)
include hp

theorem verticalBudget_data :
    Measurable (A.verticalBudget w B) ∧ Integrable (A.verticalBudget w B) volume ∧
    (∫ y, A.verticalBudget w B y) = 1+A.I w B := by
  have hg := A.fisher_growth w B hp
  have hh := (Mode.Growth.const 1).add hg
  refine ⟨((A.slice w).measurable_u.mul hh.measurable).indicator measurableSet_Ioi,
    (integrable_indicator_iff measurableSet_Ioi).mpr (hh.integrable w),?_⟩
  rw [verticalBudget,integral_indicator measurableSet_Ioi]
  exact (A.avg_add w (Mode.Growth.const 1) hg).trans (by rw [A.avg_const]; rfl)

end Stage

end
end LSV.Calibration.CIR
