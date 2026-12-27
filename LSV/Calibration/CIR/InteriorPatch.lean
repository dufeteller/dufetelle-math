/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorStrip

/-!
# A translated interior estimate on a single small parabolic rectangle
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

variable {S : Set Pt} {D F : Field} {δ C : ℝ}

variable {W : Strip S}


theorem moment_mono {Q : Set Pt} (hs : IsCompact S) (h : Q ⊆ S) (hf : Bdd f) (hp : 0 ≤ p) :
    moment Q f p ≤ moment S f p :=
  setIntegral_mono_set (on_compact (power_bdd hf hp) hs) (ae_of_all _ fun _ => by positivity)
    (ae_of_all _ fun _ => @h _)

theorem moment_pos (S : Set Pt) (f : Field) (p : ℝ) : 0 ≤ moment S f p :=
  integral_nonneg (fun _ => by positivity)

theorem patch (h : Local m M L K W A D F) (hs : IsCompact S) (hp : 0 ≤ p)
    (hw : WindowBound m M K p δ C) (hc : 0 < C) (hr : 0 < r)
    (hu : r ≤ 1) (hl : L*r ≤ δ) (hz : rect (origin z r) r ⊆ S) :
    moment (rect z (r*(1/16))) W.g p ≤
      C*(1/r)^p*(moment S W.u p + moment S F p) := by
  have he := hw (F := F ∘ zoom (origin z r) r) (h.scaled hr hz) hl (h.force.comp (zoom_cont _ _).measurable)
    (h.equation hr hu hz)
  have hj := mul_le_mul_of_nonneg_left he (pow_pos hr 3).le
  rw [mul_left_comm _ C,mul_add,shrink_norm W hr hz hp,← zoom_norm _ hr h.force hp] at hj
  rw [window_norm W hr hz hp,mul_assoc C,mul_add ((1/r)^p)]
  refine hj.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (moment_mono hs hz W.bu hp) (by positivity)) ?_) hc.le)
  exact (moment_mono hs hz h.force hp).trans
    (le_mul_of_one_le_left (moment_pos ..) (one_le_rpow ((one_le_div hr).mpr hu) hp))

def rad (R : ℝ) (n : ℕ) := R*(1/2:ℝ)^n

theorem rad_pos (hr : 0 < R) (n : ℕ) : 0 < rad R n := by unfold rad; positivity

theorem choose_rad (hr : 0 < R) (hδ : 0 < δ) (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 16*rad R n ≤ 1 ∧ L*(16*rad R n) ≤ δ ∧ 2*(16*rad R n) ≤ η := by
  let d := min 1 (min (δ/(|L|+1)) (η/2))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < d/(16*R) by positivity)
    (by norm_num : (1:ℝ)/2 < 1)
  have hu : 16*rad R n ≤ d := by
    unfold rad
    linarith only [(lt_div_iff₀ (by positivity : 0 < 16*R)).mp hn]
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp hu
  obtain ⟨hu₃,hu₄⟩ := le_min_iff.mp hu₂
  refine ⟨n,hu₁,?_,by linarith⟩
  have hb := (le_div_iff₀ (by positivity : 0 < |L|+1)).mp hu₃
  have he : L ≤ |L|+1 := by linarith [le_abs_self L]
  rw [mul_comm L]
  exact (mul_le_mul_of_nonneg_left he (mul_pos (by norm_num) (rad_pos hr n)).le).trans hb

end InteriorLp

end
end LSV.Calibration.CIR
