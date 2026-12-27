/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogEquation

/-!
# Construction of the dyadic data directly from the density equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

variable {G : ℝ × ℝ → ℝ}

namespace Flow
variable (A : Flow I N Q G E)


def levels (N : ℕ) (Q : ℝ × ℝ → ℝ) (l : ℝ) (n : ℕ) := approx N Q (scale l n)
def target (Q : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := log (Q z)

include A

theorem target_price (hn : N ≠ 0) (hr : 0 < r) (hz : z ∈ slab I) :
    |price (target Q) z| ≤ Model.size N Q E r z := by
  have hp := A.pos z hz
  have hc : ContDiffAt ℝ ∞ (target Q) z := (A.point hz).log hp.ne'
  have he := (hx hc).unique ((hx (A.point hz)).log hp.ne')
  rw [he,abs_div,abs_of_pos hp]
  apply le_of_pow_le_pow_left₀ hn (zero_le_one.trans (A.size_ge N hr hz))
  rw [A.size_eq hn hr hz]
  apply le_add_of_le_of_nonneg ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact A.score_cost _ hz))
  have hh := A.continuous (t := z.1) hz
  exact div_nonneg
    (local_pos hr hh.2 (fun y => A.cost_pos (z := (z.1,y)) hz) _).le
    (local_pos (half_pos hr) hh.1 (fun y => A.pos (z.1,y) hz) _).le

theorem build (hn : N ≠ 0) (hl : l ∈ Ioc (0:ℝ) 1) (hc : 16 ≤ C)
    (hk : ∀ r > (0:ℝ), ∀ y, r*|deriv (kernel N r) y| ≤ (C/2)*base r y^(N-1)) :
    Levels (slab I) (target Q) (levels N Q l) (Model.control N Q E l C) l := by
  have hc' : 0 ≤ C := by linarith
  refine ⟨fun z hz => (A.point hz).log (A.pos _ hz).ne',
    fun z hz n => A.regular hn (scale_pos hl.1 n) A.smooth hz,
    fun z hz => ?_,fun z hz => A.local_control N hc' hl hz,
    fun z hz => ?_,fun z hz n => ?_,fun z hz n => ?_,fun z hz n h => ?_⟩
  · exact (mean_limit hn hl.1 (A.continuous (t := z.1) hz).1 z.2).log (A.pos _ hz).ne'
  · exact (A.target_price hn (scale_pos hl.1 0) hz).trans (le_mul_of_one_le_left
      (zero_le_one.trans (A.size_ge N (scale_pos hl.1 _) hz)) (by linarith))
  · have hr := scale_pos hl.1 n
    have W := A.scale_data hn hr hz
    rw [levels,(A.log_derivatives hn hr hz).2]
    exact (W.spatial (A.score_line hz) (fun y => A.score_cost (z.1,y) hz)).trans
      (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ C) W.size.le)
  · have hr := scale_pos hl.1 n
    have W := A.scale_data hn hr hz
    rw [levels,(A.log_derivatives hn hr hz).1]
    have hh := W.temporal (slice_cont (t := z.1) A.flux hz)
      (fun y => A.flux_cost (z.1,y) hz) (half_pos (by linarith : 0 < C)).le (hk _ hr)
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  exact signal (A.scale_data hn (scale_pos hl.1 n) hz) (A.score_line hz)
    (fun y => hx (A.point (z := (z.1,y)) hz)) (fun y => A.score_cost (z.1,y) hz) hl hc h

end Flow

end LogApprox
end
end LSV.Calibration.CIR
