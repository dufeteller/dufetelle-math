/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicQuotient
import LSV.Interval.TargetSections

/-!
# Passing weak price derivatives through the factor integral
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (SectionDerivative sectionDerivative_univ_iff)
open scoped ContDiff
namespace Projection
variable {f g : ℝ × ℝ → ℝ} {a : ℝ → ℝ}


def project (f : ℝ × ℝ → ℝ) (x : ℝ) := ∫ y, f (x,y) ∂ray

structure Control (f : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable f
  rows : ∀ᵐ x, Integrable (fun y => f (x,y)) ray
  bound : LocallyIntegrable (project fun z => ‖f z‖) volume

theorem localized (hf : Measurable f) (ha : LocallyIntegrable a volume)
    (hh : ∀ᵐ x, Integrable (fun y => f (x,y)) ray ∧ (∫ y, ‖f (x,y)‖ ∂ray) ≤ a x) :
    Control f := by
  refine ⟨hf,hh.mono fun _ h => h.1,locallyIntegrable_iff.mpr fun k hk =>
    (ha.integrableOn_isCompact hk).mono'
      hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_of_ae hh] with x hx
  rw [project,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hx.2

theorem Control.local_row (h : Control f) : LocallyIntegrable (project f) volume := by
  refine locallyIntegrable_iff.mpr fun k hk =>
    (h.bound.integrableOn_isCompact hk).mono'
      h.meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  exact ae_of_all _ fun _ => norm_integral_le_integral_norm _

theorem Control.exchange (h : Control f) (ha : Continuous a) (hk : HasCompactSupport a) :
    (∫ x, project f x * a x) = ∫ y, ∫ x, f (x,y) * a x ∂volume ∂ray := by
  have hi : Integrable (fun z => f z * a z.1) (volume.prod ray) := by
    refine (integrable_prod_iff (h.meas.mul (ha.measurable.comp measurable_fst)).aestronglyMeasurable).mpr
      ⟨h.rows.mono fun x hx => hx.mul_const (a x),?_⟩
    have hu := h.bound.integrable_smul_right_of_hasCompactSupport ha.norm hk.norm
    simpa only [smul_eq_mul,project,Pi.mul_apply,Function.comp_apply,norm_mul,integral_mul_const] using hu
  simp only [project,← integral_mul_const]
  exact integral_integral_swap hi

theorem derivative (hf : Control f) (hg : Control g)
    (h : ∀ᵐ y ∂ray, SectionDerivative univ (fun x => f (x,y)) (fun x => g (x,y))) :
    SectionDerivative univ (project f) (project g) := by
  refine (sectionDerivative_univ_iff ..).2 ⟨hf.local_row,hg.local_row,fun φ hs hk => ?_⟩
  rw [hg.exchange hs.continuous hk,hf.exchange (hs.continuous_deriv (by simp)) hk.deriv,
    ← integral_neg]
  exact integral_congr_ae (h.mono fun _ hy => ((sectionDerivative_univ_iff ..).1 hy).2.2 φ hs hk)

end Projection
end
end LSV.Calibration.CIR
