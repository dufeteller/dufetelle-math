/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceSecond
import LSV.Calibration.CIR.RegularizedTarget

/-!
# Spatial Steklov averages with unchanged coefficient bounds
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (SectionDerivative)
namespace Regularization
variable {a : Field} {T r x y t : ℝ} (H : V5.Elliptic a T)


def average (a : Field) (r : ℝ) (z : ℝ × ℝ) :=
  (∫ s in Ioc (0:ℝ) r, a (z.1,z.2+s))/r

theorem measurable (ha : Measurable a) (r : ℝ) : Measurable (average a r) := by
  have hm : Measurable (fun w : (ℝ × ℝ) × ℝ => a (w.1.1,w.1.2+w.2)) :=
    ha.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.div_const r

include H

theorem segment (ht : t ∈ Icc 0 T) (x r : ℝ) :
    IntegrableOn (fun s => a (t,x+s)) (Ioc 0 r) :=
  (((H.lip t ht).continuous.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

omit H in
theorem segment_const (hr : 0 < r) (v : ℝ) : (∫ _ in Ioc (0:ℝ) r, v)/r = v := by
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hr.le,sub_zero,smul_eq_mul,mul_div_cancel_left₀ _
    hr.ne']

theorem bounds (hr : 0 < r) (ht : t ∈ Icc 0 T) (x : ℝ) :
    average a r (t,x) ∈ Icc H.lo H.hi := by
  constructor
  · exact (segment_const hr H.lo).ge.trans (div_le_div_of_nonneg_right
      (integral_mono (integrable_const _) (segment H ht x r) fun _ => (H.bounds t ht _).1) hr.le)
  exact (div_le_div_of_nonneg_right
    (integral_mono (segment H ht x r) (integrable_const _) fun _ => (H.bounds t ht _).2) hr.le).trans_eq
      (segment_const hr H.hi)

theorem lip (hr : 0 < r) (ht : t ∈ Icc 0 T) :
    LipschitzWith H.K (fun x => average a r (t,x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,average,average,← sub_div,← integral_sub (segment H ht x r) (segment H ht y r),
    norm_div,Real.norm_of_nonneg hr.le]
  apply le_trans _ (segment_const hr ((H.K:ℝ)*dist x y)).le
  apply div_le_div_of_nonneg_right _ hr.le
  apply norm_integral_le_of_norm_le (integrable_const _)
  refine ae_of_all _ fun s => ?_
  rw [← dist_eq_norm]
  simpa only [dist_add_right] using (H.lip t ht).dist_le_mul (x+s) (y+s)

theorem error (hr : 0 < r) (ht : t ∈ Icc 0 T) (x : ℝ) :
    |average a r (t,x)-a (t,x)| ≤ H.K*r := by
  rw [average,← segment_const hr (a (t,x)),← sub_div,← integral_sub (segment H ht x r)
    (integrable_const _),← Real.norm_eq_abs,norm_div,Real.norm_of_nonneg hr.le]
  apply le_trans _ (segment_const hr ((H.K:ℝ)*r)).le
  apply div_le_div_of_nonneg_right _ hr.le
  apply norm_integral_le_of_norm_le (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [← dist_eq_norm]
  apply ((H.lip t ht).dist_le_mul _ _).trans
  rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hs.1]
  exact mul_le_mul_of_nonneg_left hs.2 H.K.coe_nonneg

end Regularization

end
end LSV.Calibration.CIR
