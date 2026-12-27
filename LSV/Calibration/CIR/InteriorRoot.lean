/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorExcess

/-!
# Control at the starting cylinder from the full energy estimate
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

abbrev core := V5.Parabolic.cylinder (1/4)

def base (m M : ℝ) := 2*interior m M (1/4) 1

theorem base_pos (hm : 0 < m) (M : ℝ) : 0 < base m M :=
  mul_pos (by norm_num) (interior_pos hm M (by norm_num) (by norm_num))

theorem Regular.energy_control (H : Regular m M L U A) :
    (∫ w in core, U.g w^2) ≤ base m M * energy 1 (data U A) := by
  have hc := U.caccioppoli H.positive (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (1:ℝ)/4 < 1) le_rfl H.measurable H.diffusion
  have hi := (data_bdd U H.measurable).sq.on_box 1
  have hh : energy 1 U.u ≤ energy 1 (data U A) :=
    integral_mono (U.bu.sq.on_box 1) hi fun w =>
      sq_le_sq.mpr ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _))
  have he : energy 1 (U.error A) ≤ energy 1 (data U A) :=
    integral_mono ((U.error_bdd H.measurable).sq.on_box 1) hi fun w =>
      sq_le_sq.mpr ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _))
  have hk : (∫ w in core, U.g w^2) ≤ energy (1/4) U.g :=
    setIntegral_mono_set (U.bg.sq.on_box _) (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun w hw => ⟨⟨by linarith [hw.1.1],hw.1.2⟩,hw.2⟩)
  refine (hk.trans hc).trans ((mul_le_mul_of_nonneg_left (add_le_add hh he)
    (interior_pos H.positive M (by norm_num) (by norm_num)).le).trans_eq ?_)
  unfold base
  ring

theorem Regular.large (H : Regular m M L U A) (ht : 0 < t) {δ : ℝ} (hd : 0 < δ)
    (hc : δ ≤ 1/(16*base m M))
    (hu : 8*t*volume.real core < ∫ w in core, U.g w^2) :
    total core U.g (128*t) ≤ 2*base m M*total (box 1) (data U A) (δ*t) := by
  have hb := base_pos H.positive M
  have h₀ : volume.real (box 1) = 2 := by
    simpa only [V5.Parabolic.cylinder,one_pow,mul_one,box] using cylinder_mass one_pos
  have hv := tail_control (box_compact 1) (data_bdd U H.measurable) (mul_pos hd ht).le
  rw [h₀] at hv
  rw [core,cylinder_mass (by norm_num : (0:ℝ) < 1/4)] at hu
  have he : total core U.g (128*t) ≤ ∫ w in core, U.g w^2 :=
    integral_mono (on_compact (tail_bdd U.bg _) (cylinder_compact _))
      (on_compact U.bg.sq (cylinder_compact _)) fun w => (tail_range ..).2
  have hh := H.energy_control.trans (mul_le_mul_of_nonneg_left hv hb.le)
  unfold core at he hh ⊢
  linarith only [hu,hh,he,mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity : 0 < 16*base m M)).mp hc) ht.le]

end InteriorLp

end
end LSV.Calibration.CIR
