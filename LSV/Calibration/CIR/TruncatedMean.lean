/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RationalCut

/-!
# Vertical compensation at finite rank under the plain entropy
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (w : Inputs ι) (B : Barrier A.P A.U)

open Truncation
open Mode.Growth (const)
variable {r : ℝ}


def massR (r : ℝ) := A.avg w (cut A.P.ν r)
def workR (r : ℝ) := A.avg w (fun y => cut A.P.ν r y * A.xScore w y)
def proxy (r : ℝ) := log (A.M w) - log (A.massR w r + r*A.M w)
def motion (r : ℝ) := -A.workR w r / (A.massR w r + r*A.M w)

theorem massR_nonneg (hr : 0 < r) : 0 ≤ A.massR w r :=
  A.avg_nonneg w fun _ hy => (cut_bounds A.P.positive hr hy).1

theorem denom_pos (hr : 0 < r) : 0 < A.massR w r + r*A.M w :=
  add_pos_of_nonneg_of_pos (A.massR_nonneg w hr) (mul_pos hr (A.M_pos w))

variable (hp : B.Polynomial)
include hp

theorem massR_identity (hr : 0 < r) :
    A.P.ν * (A.massR w r - 1) = A.avg w (fun y => y * A.g w B y * tail r y) := by
  have hn := A.P.positive
  have hu := tail_growth (m := A.U.mode) hr
  have hv := cut_growth (m := A.U.mode) hn hr
  have hg := (Mode.Growth.id.mul (A.g_growth w B hp)).mul hu
  have hh := A.vertical_parts w B hp hu (slope_growth hr) (fun _ hy => derivative hr hy)
  have he : A.avg w (fun y => A.P.ν*(1-cut A.P.ν r y) + y*A.g w B y*tail r y) = 0 := by
    refine (A.avg_congr w ?_).trans hh
    intro y hy
    unfold cut tail Truncation.slope
    field_simp
    ring
  rw [A.avg_add w ((const _).mul ((const _).sub hv)) hg,A.avg_const_mul,
    A.avg_sub w (const _) hv,A.avg_const] at he
  unfold massR
  linarith

theorem massR_cost (hw : A.U.mode = .plain) (hr : 0 < r) :
    (A.massR w r - 1)^2 ≤ r * (A.I w B / A.P.ν^2) := by
  have hn := A.P.positive
  have hu := tail_growth (m := A.U.mode) hr
  have hg := (Mode.Growth.id.mul (A.g_growth w B hp)).mul hu
  have he := A.avg_square w (const r) (A.fisher_growth w B hp) hg (fun y hy => by
    rw [fisher,hw,Mode.w,mul_one]
    refine ⟨hr.le,by positivity,?_⟩
    have hh := (tail_bounds hr hy).2.2
    exact (show (y * A.g w B y * tail r y)^2 =
      (y * tail r y^2) * (y * A.g w B y^2) by ring).trans_le
      (mul_le_mul_of_nonneg_right hh (by positivity)))
  rw [A.avg_const,← A.massR_identity w B hp hr,mul_pow] at he
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact he
end Stage

end
end LSV.Calibration.CIR
