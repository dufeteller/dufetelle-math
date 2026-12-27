/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalMeasure

/-!
# Transport of Lebesgue integrals and occupation densities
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

theorem jplane (g : ℝ) : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (jac g z.2)) :=
  ((mj g).comp measurable_snd).ennreal_ofReal

theorem jspace (g : ℝ) : Measurable (fun z : Point => ENNReal.ofReal (jac g z.2.2)) :=
  ((mj g).comp measurable_snd.snd).ennreal_ofReal

theorem formula (hg : 0 < g) (f : ℝ × ℝ → ℝ) :
    (∫ z, f z) = ∫ z : ℝ × ℝ,jac g z.2 * f (plane hg z) := by
  rw [← (planar hg).integral_comp (plane hg).measurableEmbedding,
    integral_withDensity_eq_integral_toReal_smul (jplane g) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (nonneg g _),smul_eq_mul]

theorem integrable (hg : 0 < g) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Integrable f volume ↔ Integrable (fun z : ℝ × ℝ => jac g z.2*f (plane hg z)) volume := by
  rw [← (planar hg).integrable_comp hf.aestronglyMeasurable,
    integrable_withDensity_iff_integrable_smul' (jplane g) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (nonneg g _),smul_eq_mul,Function.comp_apply]

theorem integrated (hg : 0 < g) {f : Point → ℝ} (hf : Measurable f) :
    Integrable f (κ.prod volume) ↔
      Integrable (fun z : Point => jac g z.2.2*f (space hg z)) (κ.prod volume) := by
  rw [← (spacetime (κ := κ) hg).integrable_comp hf.aestronglyMeasurable,
    integrable_withDensity_iff_integrable_smul' (jspace g) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (nonneg g _),smul_eq_mul,Function.comp_apply]

def density (hg : 0 < g) (p : Point → ℝ) (z : Point) := jac g z.2.2 * p (space hg z)

theorem twice (hg : 0 < g) (z : Point) : space hg (space hg z) = z :=
  (space hg).left_inv z

theorem push (hg : 0 < g) {p : Point → ℝ} (hp : Measurable p) :
    ((κ.prod volume).withDensity (fun z => ENNReal.ofReal (p z))).map (space hg) =
      (κ.prod volume).withDensity (fun z => ENNReal.ofReal (density hg p z)) := by
  ext1 s hs
  erw [Measure.map_apply (space hg).measurable hs,withDensity_apply _ ((space hg).measurable hs),
    withDensity_apply _ hs,← lintegral_indicator ((space hg).measurable hs),
    ← (spacetime (κ := κ) hg).lintegral_comp (hp.ennreal_ofReal.indicator
      ((space hg).measurable hs)),lintegral_withDensity_eq_lintegral_mul _ (jspace g)
      ((hp.ennreal_ofReal.indicator ((space hg).measurable hs)).comp (space hg).measurable),
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro z
  have he : space hg z ∈ space hg ⁻¹' s ↔ z ∈ s := by
    change space hg (space hg z) ∈ s ↔ _
    rw [twice]
  simp only [Pi.mul_apply,Function.comp_apply]
  by_cases hz : z ∈ s
  · erw [indicator_of_mem (he.mpr hz),indicator_of_mem hz,density,ENNReal.ofReal_mul (nonneg g _)]
  erw [indicator_of_notMem (mt he.mp hz),indicator_of_notMem hz,mul_zero]

end Change
end CIRLoading

end
end LSV.Calibration.V5
