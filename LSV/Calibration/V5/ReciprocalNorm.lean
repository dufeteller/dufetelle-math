/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalWeak

/-!
# Spatial and mixed time norms of localized reciprocal fields
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.Calibration.V5
noncomputable section


open LSV.Interval (Point Cylinder)
open scoped ContDiff
namespace CIRLoading
namespace Change

variable {g : ℝ} {κ : Measure ℝ} [SFinite κ]

variable {f D : Point → ℝ} {w : ℝ → ℝ} {p r : ℝ}


def mapped (hg : 0 < g) (w : ℝ → ℝ) (f : Point → ℝ) (z : Point) :=
  w (reciprocal g z.2.2)*f (space hg z)

def mass (f : Point → ℝ) (t : ℝ) := ∫ z, |f (t,z)|

theorem mass_m (hf : Measurable f) : Measurable (mass f) :=
  (continuous_abs.measurable.comp hf).stronglyMeasurable.integral_prod_right'.measurable

structure Mixed (κ : Measure ℝ) (p r : ℝ) (f : Point → ℝ) : Prop where
  measurable : Measurable f
  power : MemLp f (ENNReal.ofReal p) (κ.prod volume)
  time : p = 1 → MemLp (mass f) (ENNReal.ofReal r) κ

namespace Mixed

omit [SFinite κ] in
theorem absolute (h : Mixed κ p r f) (hp : 0 < p) :
    Integrable (fun z => |f z|^p) (κ.prod volume) := by
  have hi := (integrable_norm_rpow_iff h.power.aestronglyMeasurable
    (by simpa using hp : ENNReal.ofReal p ≠ 0) (by simp : ENNReal.ofReal p ≠ ⊤)).mpr h.power
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp.le] using hi

theorem local_slice (h : Mixed κ p r f) (hp : 1 ≤ p) :
    ∀ᵐ t ∂κ, LocallyIntegrable (fun z => f (t,z)) volume := by
  filter_upwards [(h.absolute (one_pos.trans_le hp)).prod_right_ae] with t ht
  exact locallyIntegrable_of_abs_rpow _ _ hp
    (h.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ht

omit [SFinite κ] in
theorem one (h : Mixed κ 1 r f) : Integrable f (κ.prod volume) :=
  memLp_one_iff_integrable.mp (by simpa using h.power)

theorem sum (h : Mixed κ p r f) (hD : Mixed κ p r D) :
    Mixed κ p r (f + D) := by
  refine ⟨h.measurable.add hD.measurable,h.power.add hD.power,?_⟩
  intro he
  subst p
  apply ((h.time rfl).add (hD.time rfl)).mono'
    (mass_m (h.measurable.add hD.measurable)).aestronglyMeasurable
  filter_upwards [h.one.prod_right_ae,hD.one.prod_right_ae] with t hf hd
  rw [Real.norm_of_nonneg (show 0 ≤ mass (f+D) t from integral_nonneg (fun _ => abs_nonneg _))]
  unfold mass
  simp only [Pi.add_apply]
  rw [← integral_add hf.abs hd.abs]
  exact integral_mono (hf.add hd).abs (hf.abs.add hd.abs) (fun _ => abs_add_le ..)

theorem mapping (hg : 0 < g) (hw : Weight w) (h : Mixed κ p r f) (hp : 0 < p) :
    Mixed κ p r (mapped hg w f) := by
  have hm : Measurable (mapped hg w f) :=
    (hw.smooth.continuous.measurable.comp ((line hg).measurable.comp measurable_snd.snd)).mul
      (h.measurable.comp (space hg).measurable)
  obtain ⟨C,hC,hb⟩ := hw.bound g p hp
  have hi : Integrable (fun z => |mapped hg w f z|^p) (κ.prod volume) := by
    apply (integrated hg ((continuous_abs.measurable.comp hm).pow_const p)).mpr
    apply ((h.absolute hp).const_mul C).mono'
      (((mj g).comp measurable_snd.snd).mul
        (((continuous_abs.measurable.comp hm).pow_const p).comp (space hg).measurable)).aestronglyMeasurable
    filter_upwards with z
    have hu : mapped hg w f (space hg z) = w z.2.2 * f z := by
      unfold mapped
      rw [twice,show (space hg z).2.2 = reciprocal g z.2.2 from rfl,inv_all hg z.2.2]
    change ‖jac g z.2.2*|mapped hg w f (space hg z)|^p‖ ≤ C*|f z|^p
    rw [hu,Real.norm_of_nonneg (mul_nonneg (nonneg g _) (by positivity)),
      abs_mul,mul_rpow (abs_nonneg _) (abs_nonneg _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
  refine ⟨hm,memLp_of_integrable_abs_rpow _ _ hp hm.aestronglyMeasurable hi,?_⟩
  intro he
  subst p
  simp only [rpow_one] at hb
  apply ((h.time rfl).const_mul C).mono' (mass_m hm).aestronglyMeasurable
  filter_upwards [h.one.prod_right_ae] with t ht
  rw [Real.norm_of_nonneg (show 0 ≤ mass (mapped hg w f) t from integral_nonneg
    (fun _ => abs_nonneg _))]
  change (∫ z, |pull hg w (fun z => f (t,z)) z|) ≤ C * ∫ z,|f (t,z)|
  rw [formula hg,← integral_const_mul]
  have he (z : ℝ × ℝ) : jac g z.2 * |pull hg w (fun z => f (t,z)) (plane hg z)| ≤ C * |f (t,z)| := by
    rw [back,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  exact integral_mono_of_nonneg (ae_of_all _ (fun _ => mul_nonneg (nonneg g _) (abs_nonneg _)))
    (ht.abs.const_mul C) (ae_of_all _ he)

end Mixed

end Change
end CIRLoading

end
end LSV.Calibration.V5
