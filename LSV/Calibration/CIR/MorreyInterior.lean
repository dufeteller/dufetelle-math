/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreyGradient

/-!
# A uniform interior spatial Hölder estimate for bounded divergence flows
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}


variable {m L B C : ℝ} {A : Field}

theorem flux_bound (H : Controlled m M L B U A) {z : Pt}
    (hz : z ∈ V5.Parabolic.cylinder (1/4)) : |U.v z| ≤ B + |M| * |U.g z| := by
  have hh : z ∈ box 1 := ⟨⟨by linarith [hz.1.1],hz.1.2⟩,
    by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have ha := H.diffusion z hh
  have hp := H.positive.trans_le ha.1
  have hi := abs_add_le (U.error A z) (A z * U.g z)
  rw [Flow.error,sub_add_cancel,abs_mul,abs_of_pos hp] at hi
  exact hi.trans (add_le_add (H.force z hh)
    (mul_le_mul_of_nonneg_right (ha.2.trans (le_abs_self _)) (abs_nonneg _)))

theorem budget (hs : s ∈ Ico (1/2:ℝ) 1) (hb : 0 < B) (hc : 0 < C)
    (H : Controlled m M L B U A)
    (hu : (∫ z in cylinder (1/4), |U.g z|^exponent s) ≤ C*B^exponent s)
    (hx : x ∈ space (1/8)) (hy : y ∈ space (1/8)) (hh : 0 < h) (he : y-x = h) :
    Budget U h x y ((1+(1+|M|)*(1+C))*B*h^s) := by
  have ht : h ≤ 1 := by linarith [hx.1,hy.2]
  have hg := local_mass hs hb hu hx hy hh he
  refine ⟨hh,ht,he,by positivity,hg.trans ?_,?_⟩
  · have hh' : 1+C ≤ 1+(1+|M|)*(1+C) :=
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg M))).trans
        (le_add_of_nonneg_left zero_le_one)
    gcongr
  let := cell_finite h x y
  have hi : IntegrableOn (fun z => |U.v z|) (cell h x y) :=
    (U.bv.integrable measurable_id).abs
  have hj : IntegrableOn (fun z => |U.g z|) (cell h x y) :=
    (U.bg.integrable measurable_id).abs
  have hl := integral_mono_ae hi ((integrable_const B).fun_add (hj.const_mul |M|))
    ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono
      fun _ hz => flux_bound H (cell_subset hx hy hh he hz))
  rw [integral_add (integrable_const _) (hj.const_mul _),setIntegral_const,
    cell_volume hh he,smul_eq_mul,integral_const_mul] at hl
  refine hl.trans ((add_le_add (height_term hs.2.le hh ht hb)
    (mul_le_mul_of_nonneg_left hg (abs_nonneg M))).trans ?_)
  linarith only [show 0 ≤ h^2*((1+C)*B*h^s) by positivity]

theorem interior (hm : 0 < m) (M L : ℝ) (hs : s ∈ Ico (1/2:ℝ) 1) :
    ∃ C > 0, ∀ {B : ℝ} {U : Flow} {A : Field}, Controlled m M L B U A →
      0 < B → Modulus U s (C*B) := by
  obtain ⟨C,hc,h⟩ := interior_gradient hm M L (exponent_pos hs)
  refine ⟨524300*(1+(1+|M|)*(1+C)),by positivity,?_⟩
  intro B U A H hb
  rw [mul_assoc]
  exact iterate (fun x hx y hy he =>
    budget hs hb hc H (h H hb) hx hy (sub_pos.mpr he) rfl) ⟨hs.1,hs.2.le⟩ (by positivity)

end Morrey

end
end LSV.Calibration.CIR
