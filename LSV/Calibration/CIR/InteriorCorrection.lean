/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorSplit

/-!
# Absolute error for the pairing of the smoothed time score with one bin
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}

open InteriorFlow
variable {f g : Field}

variable {N k : ℕ} {r : ℝ}

open LogApprox (clock)

variable (A : Gate.Room D.T j c d) {ε : ℝ} {Q : Field}

variable {w : ℝ} (s : Dynamic.Tuning p w (decay P)) {B H : ℝ}


def correction (j : ℕ) (Q : Field) (z : ℝ × ℝ) :=
  Gate.keep D.T j z*(rate Q z-U.β z)*U.jump n i z

def Accurate (l : ℝ) (j : ℕ) (Q : Field) :=
  Integrable (U.correction n i j Q) U.law ∧ |∫ z, U.correction n i j Q z ∂U.law| ≤ l

include A in
theorem accurate (hl : 0 < l) :
    ∀ᶠ k : ℕ in atTop, U.Accurate n i l j (U.smoothQ c d k) := by
  let R := 2*(C P.ν*(3*Bin.K*width P n))
  have hs := SmoothCut.pos P.ν
  have hv := zero_lt_one.trans_le (width_one P n)
  have hk := zero_lt_one.trans_le Bin.K_one
  have hr : 0 < R := by unfold R; positivity
  filter_upwards [U.loss_small A (div_pos hl hr)] with k h
  have hm := (lsvMollify_smooth k _ (U.qClip_int (room_interior A))).continuous.measurable
  have hg : Measurable (U.correction n i j (U.smoothQ c d k)) :=
    ((Gate.keep_meas D.T j).mul ((rate_meas _ hm).sub U.score.measurable)).mul (U.jump_meas n i)
  have hh := h.scale hr.le
  rw [mul_div_cancel₀ _ hr.ne'] at hh
  apply hh.dominate hg.aestronglyMeasurable
  filter_upwards [U.paid_values] with z hz
  rw [correction,abs_mul,mul_comm R]
  exact mul_le_mul_of_nonneg_left (U.jump_bound n i hz) (abs_nonneg _)
end Quadratic.Construction
end
end LSV.Calibration.CIR
