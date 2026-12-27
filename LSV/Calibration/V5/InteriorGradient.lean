/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.JohnNirenberg
import LSV.Calibration.V5.MeanOscillation

/-!
# Interior Lᵖ gradient control in one space dimension for every finite p
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable {m M L B p : ℝ} {U : Flow} {A : Field}

theorem unit_rect : rect (0,0) (1/4) = cylinder (1/4) := by
  simp [rect,cylinder,time,space]

theorem normalized_cost (U : Flow) (z : Pt) (r b : ℝ) :
    localCost z r (centered (b/B) (fun w => U.g w/B)) =
      localCost z r (centered b U.g) / B^2 := by
  simp only [localCost,centered,← sub_div,div_pow,integral_div]

/-- A divergence equation with bounded solution and bounded forcing,
in a unit backward cylinder. No modulus of continuity of the diffusion
in time, no spatial derivative of the force and no second derivative
of the diffusion enter the constant. -/
theorem interior_gradient (hm : 0 < m) (M L : ℝ) (hp : 1 ≤ p) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B : ℝ} {U : Flow} {A : Field}, Controlled m M L B U A →
      0 < B → (∫ w in cylinder (1/4), |U.g w|^p) ≤ D*B^p := by
  obtain ⟨C,hC,H⟩ := bmo hm M L
  let K := max C (8*coarse m M)
  have hc := coarse_pos hm M
  have hk : 0 < K := by unfold K; positivity
  have hD := zero_lt_one.trans_le (cap_ge hk.le hp)
  refine ⟨cap K p * (K+1) * (2*(1/4)^3),by positivity,?_⟩
  intro B U A h hB
  let g : Field := fun w => U.g w/B
  have hg : Continuous g := U.cg.div_const B
  have hs (z : Pt) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4)
      (hz : rect z r ⊆ rect (0,0) (1/4)) :
      ∃ b : ℝ, localCost z r (centered b g) ≤ K * volume.real (rect z r) := by
    have hu : z ∈ cylinder (1/4) := by
      rw [← unit_rect]
      exact hz ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,
        sub_le_self _ hr.le,le_add_of_nonneg_right hr.le⟩
    obtain ⟨b,hb⟩ := H h z hu r ⟨hr,hr'⟩
    refine ⟨b/B,?_⟩
    unfold g
    rw [normalized_cost U,rect_measure z hr,div_le_iff₀ (by positivity)]
    have hh : C ≤ K := le_max_left _ _
    exact hb.trans (mul_le_mul_of_nonneg_right (by
      nlinarith only [mul_le_mul_of_nonneg_right (show C ≤ K*2 by linarith)
        (pow_nonneg hr.le 3)]) (sq_nonneg _))
  have h₀ : localCost (0,0) (1/4) (centered (0/B) g) ≤ K * volume.real (rect (0,0) (1/4)) := by
    unfold g
    rw [normalized_cost U,rect_measure _ (by norm_num : (0:ℝ) < 1/4),
      div_le_iff₀ (by positivity),show centered 0 U.g = U.g by funext w; simp [centered]]
    have hw : ((0:ℝ),(0:ℝ)) ∈ cylinder (1/4) := by norm_num [cylinder,time,space]
    refine (h.local_energy hw (by norm_num) le_rfl).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hh : 8*coarse m M ≤ K := le_max_right _ _
    linarith
  have he := john_nirenberg hg hp hk.le (by norm_num : (0:ℝ) < 1/4) (by norm_num) hs h₀
  rw [rect_measure _ (by norm_num : (0:ℝ) < 1/4),unit_rect] at he
  simp only [power,g,zero_div,sub_zero,abs_div,abs_of_pos hB,Real.div_rpow (abs_nonneg _) hB.le,
    integral_div] at he
  exact (div_le_iff₀ (rpow_pos_of_pos hB p)).mp he

end
end LSV.Calibration.V5.Parabolic
