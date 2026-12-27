/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorRoot

/-!
# Good lambda inequality for the interior price gradient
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

theorem distribution (hm : 0 < m) (M L : ℝ) (hε : ε ∈ Ioc (0:ℝ) 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {U : Flow} {A : Field}, Regular m M L U A →
      ∀ t > 0, total core U.g (128*t) ≤
        8*ε*total core U.g (t/2) + C*total (box 1) (data U A) (δ*t) := by
  obtain ⟨K,hK,h⟩ := sharp hm M L
  let δ := min (ε/K) (1/(16*base m M))
  have hb := base_pos hm M
  have he := hε.1
  have hd : 0 < δ := by unfold δ; positivity
  have hk : δ*K ≤ ε := (le_div_iff₀ hK).mp (min_le_left _ _)
  let C := max (2*base m M) (1000/δ)
  refine ⟨δ,C,hd,lt_max_of_lt_left (by positivity),?_⟩
  intro U A H t ht
  have hi := total_pos (box 1) (data U A) (δ*t)
  by_cases hu : 8*t*volume.real core < ∫ w in core, U.g w^2
  · exact (H.large ht hd (min_le_right _ _) hu).trans
      ((mul_le_mul_of_nonneg_right (le_max_left ..) hi).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (total_pos ..))))
  have hf := data_bdd U H.measurable
  obtain ⟨E,hE,hx,hfin,hb'⟩ := weak_type (tail_bdd hf (δ*t))
    (fun _ => (tail_range ..).1) (mul_pos hd ht)
  have hc : 8*t*volume.real E ≤ C * total (box 1) (data U A) (δ*t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hi)
    apply le_of_mul_le_mul_left _ hd
    rw [← mul_assoc δ (1000/δ),mul_div_cancel₀ _ hd.ne']
    unfold total
    linarith only [hb']
  refine le_trans ?_ (add_le_add le_rfl hc)
  unfold core
  rw [← unit_rect]
  refine tail_level U.bg U.cg ht (by norm_num) (by norm_num) ?_ hε hE hfin ?_
  · rw [localCost,unit_rect]
    exact le_of_not_gt hu
  intro y s hs hs' hy hy'
  have hy₀ : y ∈ core := by
    rw [core,← unit_rect]
    exact hy ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,
      sub_le_self _ hs.le,le_add_of_nonneg_right hs.le⟩
  have hr := budget_outside hx (mul_pos hd ht) hf hy₀ hs hy'
  obtain ⟨b,hb''⟩ := h H y hy₀ s ⟨hs,hs'⟩ hr
  refine ⟨b,hb''.trans ?_⟩
  rw [sq_sqrt (by positivity),rect_measure _ hs]
  linarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ s^3*t)]

end InteriorLp

end
end LSV.Calibration.CIR
