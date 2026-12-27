/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogTruncation

/-!
# Pointwise cost of the approximate logarithmic gradient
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


def expense := A.X w + A.M w + A.I w B / A.P.ν^2

theorem expense_bounds :
    0 < A.expense w B ∧ A.X w ≤ A.expense w B ∧ A.M w ≤ A.expense w B ∧
    A.I w B / A.P.ν^2 ≤ A.expense w B := by
  have ha := A.X_nonneg w
  have hm := A.M_pos w
  have hi := div_nonneg (A.I_nonneg w B) (sq_nonneg A.P.ν)
  unfold expense
  constructor
  · positivity
  exact ⟨by linarith,by linarith,by linarith⟩

theorem workR_cost (hw : A.U.mode = .plain) (hr : 0 < r) :
    A.workR w r ^ 2 ≤ A.massR w r * (Truncation.cap A.P.ν / r * (A.M w * A.X w)) := by
  have hn := A.P.positive
  have hc := cut_growth (m := A.U.mode) hn hr
  have hg := A.xScore_growth w
  rw [X,mul_div_cancel₀ _ (A.M_pos _).ne',← A.avg_const_mul w]
  apply A.avg_square w hc
    ((const _).mul ((Mode.Growth.id.mul Mode.Growth.weight).mul hg.sq)) (hc.mul hg)
  intro y hy
  obtain ⟨ha,_,hb⟩ := cut_bounds hn hr hy
  have hh : cut A.P.ν r y ≤ Truncation.cap A.P.ν/r*y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm]
    exact hb
  rw [hw,Mode.w,mul_one]
  have hp := Truncation.cap_pos hn
  refine ⟨ha,by positivity,?_⟩
  rw [mul_pow,sq (cut _ _ _),mul_assoc,← mul_assoc (Truncation.cap _ / r)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) ha

def inverseR (r : ℝ) := A.M w / (A.massR w r + r*A.M w)

theorem motion_cost (hw : A.U.mode = .plain) (hr : 0 < r) :
    r * A.motion w r ^ 2 ≤ Truncation.cap A.P.ν * A.X w * A.inverseR w r := by
  have hi := A.workR_cost w hw hr
  have hd := A.denom_pos w hr
  have hc := Truncation.cap_pos A.P.positive
  have hm := A.M_pos w
  have hx := A.X_nonneg w
  unfold motion inverseR
  rw [div_pow,neg_sq]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi (sq_nonneg _)) hr.le).trans ?_
  field_simp
  nlinarith only [mul_nonneg hx (mul_pos hr hm).le]

variable (hp : B.Polynomial) (hw : A.U.mode = .plain)
include hp hw

theorem truncation_estimates (hr : 0 < r) :
    |log (A.M w) - A.proxy w r| ≤ (2+4*|log r|)*√(r*A.expense w B) ∧
    A.inverseR w r ≤ 4*A.expense w B ∧ A.inverseR w r ≤ 1/r := by
  obtain ⟨he,_,hm,hi⟩ := A.expense_bounds w B
  have hl := A.massR_nonneg w hr
  have hb := (A.massR_cost w B hp hw hr).trans (mul_le_mul_of_nonneg_left hi hr.le)
  rw [proxy,sub_sub_cancel]
  exact ⟨Truncation.log_cost hr (A.M_pos w) he hm ((A.inverse_cost w B hp hw).trans hi) hl hb,
    denominator hr (A.M_pos w) hm hl hb⟩
end Stage

end
end LSV.Calibration.CIR
