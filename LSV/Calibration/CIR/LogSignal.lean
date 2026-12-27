/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogRange

/-!
# Large log increments force a large local score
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

variable {v w : ℝ}


theorem log_upper (ha : 0 < a) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hu : b-a ≤ 4*r*L*b) (hs : 8*r*L ≤ 1) (hv : v ∈ Icc a b) (hw : w ∈ Icc a b) :
    log v-log w ≤ 8*r*L := by
  have hp := ha.trans_le hv.1
  have hq := ha.trans_le hw.1
  have h : b ≤ 2*w := by
    linarith [hw.1,mul_le_mul_of_nonneg_right hs (ha.trans_le hv.1 |>.trans_le hv.2).le]
  rw [← Real.log_div hp.ne' hq.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hq]
  linarith [hv.2,hw.1,mul_le_mul_of_nonneg_left h (show 0 ≤ 4*r*L by positivity)]

namespace Scale
variable (W : Scale N r x L q f)
include W

theorem range (hg : Continuous g) (hd : ∀ y, HasDerivAt q (g y) y)
    (hs : ∀ y, q y*(|g y|/q y)^N ≤ f y) :
    ∃ a > (0:ℝ), ∃ b, b-a ≤ 4*r*L*b ∧
      ∀ s ∈ Ioc (0:ℝ) r, mean N s q x ∈ Icc a b := by
  have hn : (ball r x).Nonempty := ⟨x,by rw [mem_ball,sub_self,abs_zero]; exact W.positive.le⟩
  obtain ⟨u,hu,hl⟩ := isCompact_Icc.exists_isMinOn hn W.qc.continuousOn
  obtain ⟨v,hv,hh⟩ := isCompact_Icc.exists_isMaxOn hn W.qc.continuousOn
  have he (y : ℝ) (hy : y ∈ ball r x) : q y ∈ Icc (q u) (q v) := ⟨hl hy,hh hy⟩
  refine ⟨q u,W.qp u,q v,?_,fun s h => mean_range W.degree h.1 W.qc fun y hy =>
    he _ (mem_ball.mpr ((mem_ball.mp hy).trans h.2))⟩
  have hm := (Model.bounds_mass W.positive W.qc he).2
  exact ((le_abs_self _).trans ((osc hg hd hu hv).trans (W.total_gradient hg hs))).trans
    ((mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) W.size.le)).trans_eq (by ring))

theorem log_diff (hg : Continuous g) (hd : ∀ y, HasDerivAt q (g y) y)
    (hs : ∀ y, q y*(|g y|/q y)^N ≤ f y)
    (hv : v ∈ Ioc (0:ℝ) r) (hw : w ∈ Ioc (0:ℝ) r) (hl : 8*r*L ≤ 1) :
    |log (mean N v q x)-log (mean N w q x)| ≤ 8*r*L := by
  obtain ⟨a,ha,b,hb,hm⟩ := W.range hg hd hs
  exact abs_sub_le_iff.mpr ⟨log_upper ha W.size.le W.positive.le hb hl (hm v hv) (hm w hw),
    log_upper ha W.size.le W.positive.le hb hl (hm w hw) (hm v hv)⟩

end Scale

theorem signal (W : Scale N (scale l n) x L q f) (hg : Continuous g)
    (hd : ∀ y, HasDerivAt q (g y) y) (hs : ∀ y, q y*(|g y|/q y)^N ≤ f y)
    (hl : l ∈ Ioc (0:ℝ) 1) (hc : 16 ≤ C)
    (ha : threshold l n/2 ≤ |log (mean N (scale l (n+1)) q x)-log (mean N (scale l n) q x)|) :
    1 ≤ radius n^3*(C*L) := by
  have hr := radius_pos n
  have hp := hl.1
  have hm := W.size
  have hb : threshold l n/2 ≤ 8*scale l n*L := by
    rcases le_total (8*scale l n*L) 1 with h|h
    · have he : scale l (n+1) ≤ scale l n := by
        unfold scale
        rw [radius_next]
        gcongr
        linarith
      exact ha.trans (W.log_diff hg hd hs ⟨scale_pos hp _,he⟩ ⟨scale_pos hp _,le_rfl⟩ h)
    apply le_trans _ h
    unfold threshold
    linarith [mul_le_of_le_one_left hr.le hl.2,radius_le n]
  unfold threshold scale at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hm.le) (pow_nonneg hr.le 3))
  apply le_of_mul_le_mul_left _ (mul_pos hp hr)
  linarith

end LogApprox
end
end LSV.Calibration.CIR
