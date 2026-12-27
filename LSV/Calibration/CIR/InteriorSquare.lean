/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorMean

/-!
# Caccioppoli estimate with averaged forcing at twice the radius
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

namespace Regular

variable (H : Regular m M L U A)
include H

theorem local_energy (h : Budget (data U A) z r B) (hz : z ∈ V5.Parabolic.cylinder (1/4)) (hr : 0 < r) (hr' : r ≤ 1/4) :
    localCost z r U.g ≤ coarse m M * r * B^2 := by
  let R := 2*r
  have hp : 0 < R := by unfold R; positivity
  have hp' : R ≤ 1/2 := by unfold R; linarith
  let W := U.zoomed hz hp hp'
  let a := A ∘ zoom z R
  have ha : Bdd a := H.measurable.comp (zoom_cont z R).measurable
  have hs (w : Pt) (hw : w ∈ box 1) := center_mem hz hp hp' (zoom_mem z hp hw)
  have hc := W.caccioppoli H.positive (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
    le_rfl ha (fun w hw => H.diffusion _ (hs w hw))
  have hi : R ∈ Icc r (1/2:ℝ) := ⟨by unfold R; linarith,hp'⟩
  have hu : energy 1 W.u ≤ 2*(B/R)^2 := by
    have hu := h.scaled U.bu (data_bdd U H.measurable)
      (fun w => le_add_of_nonneg_right (abs_nonneg _)) hp hi
    change (∫ w in box 1, (1/R * U.u (zoom z R w))^2) ≤ _
    simp only [mul_pow,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1/R)^2)).trans_eq ?_
    ring
  have he : energy 1 (W.error a) ≤ 2*B^2 := by
    have hh := h.scaled (U.error_bdd H.measurable) (data_bdd U H.measurable)
      (fun _ => le_add_of_nonneg_left (abs_nonneg _)) hp hi
    have heq : W.error a = U.error A ∘ zoom z R := by
      funext w
      change 1*U.v (zoom z R w) - A (zoom z R w) * (1*U.g (zoom z R w)) = _
      rw [one_mul,one_mul]
      rfl
    rwa [heq]
  have hk : mass (1/2) W.g ≤ energy (1/2) W.g :=
    setIntegral_mono_set (W.bg.sq.on_box _) (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hw => cylinder_box (by norm_num) le_rfl hw)
  have hl := interior_pos H.positive M (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have hb : B^2 ≤ (B/R)^2 := by
    rw [div_pow]
    exact le_div_self (sq_nonneg _) (sq_pos_of_pos hp) (by nlinarith)
  have h₁ := (hk.trans hc).trans (mul_le_mul_of_nonneg_left
    (show energy 1 W.u + energy 1 (W.error a) ≤ 4*(B/R)^2 by linarith) hl.le)
  have h₂ : localCost z r U.g = R^3 * mass (1/2) W.g := by
    have hh := zoom_cost z hp (by norm_num : (0:ℝ) < 1/2) U.cg
    rw [show R * (1/2) = r by unfold R; ring,← U.zoomed_g hz hp hp'] at hh
    exact hh
  rw [h₂]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ R^3)).trans_eq ?_
  unfold R coarse
  field_simp
  ring

end Regular

end InteriorLp

end
end LSV.Calibration.CIR
