/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Averages
import LSV.Calibration.V5.Coefficients

/-!
# The normalized conditional moment at a finite rank

Use the tilted probability on the actual open factor interval. The bound
on the inverse conditional moment follows from averaging the inverse
variance, and is local in the dual parameter only.
-/

open MeasureTheory Set Real
open LSV.Interval (Point)
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

theorem Potential.R_one (P : Potential d) {w : Point} (hw : w ∈ d.domain) :
    1 ≤ P.R (w.1,w.2.2) :=
  (P.lower _ hw.1 _ hw.2).trans (P.upper _ hw.1 _ hw.2)

private theorem power_growth {c r s a : ℝ} (hc : 0 < c) (hr : 1 ≤ r)
    (hs : 1 < s) (ha : 0 ≤ a) (hh : a^s ≤ c*r) : ‖a‖ ≤ (1+c)*r := by
  rw [Real.norm_of_nonneg ha,add_mul,one_mul]
  rcases le_total a 1 with h|h
  · exact (h.trans hr).trans (le_add_of_nonneg_right (mul_nonneg hc.le (zero_le_one.trans hr)))
  exact ((self_le_rpow_of_one_le h hs.le).trans hh).trans (le_add_of_nonneg_left (zero_le_one.trans hr))

theorem Bounds.variance_growth (B : Bounds P D) :
    Growth P d.normalized ∧ Growth P (fun w => (d.normalized w)⁻¹) := by
  obtain ⟨C,hC,h⟩ := B.normalized_powers B.one_lt B.lt_max
  have hp (w : Point) (hw : w ∈ d.domain) : 0 < d.normalized w :=
    div_pos (d.V_pos _ hw.1 _ _ hw.2) (d.scale.positive _)
  refine ⟨⟨d.measurable_normalized,1+C,by positivity,fun w hw => ?_⟩,
    ⟨d.measurable_normalized.inv,1+C,by positivity,fun w hw => ?_⟩⟩
  · exact power_growth hC (P.R_one hw) B.one_lt (hp w hw).le
      ((le_add_of_nonneg_right (rpow_nonneg (inv_nonneg.mpr (hp w hw).le) _)).trans
        (h _ hw.1 _ _ hw.2))
  exact power_growth hC (P.R_one hw) B.one_lt (inv_nonneg.mpr (hp w hw).le)
    ((le_add_of_nonneg_left (rpow_nonneg (hp w hw).le _)).trans (h _ hw.1 _ _ hw.2))

theorem Bounds.factor_growth (B : Bounds P D) :
    Growth P d.b ∧ Growth P (fun w => d.eta w^2) := by
  have hc := B.positive
  have hb (w : Point) (hw : w ∈ d.domain) :
      |d.b w| + d.eta w^2 ≤ (1+2*B.C)*P.R (w.1,w.2.2) := by
    have hg : (|d.b w| + d.eta w^2)^B.h ≤ 2*B.C*P.R (w.1,w.2.2) := by
      convert B.growth w hw _ hw.2 using 1
      ring
    exact (le_abs_self _).trans (power_growth (by positivity) (P.R_one hw) B.one_lt
      (by positivity) hg)
  exact ⟨⟨d.mb,1+2*B.C,by positivity,fun w hw => (le_add_of_nonneg_right (sq_nonneg _)).trans (hb w hw)⟩,
    ⟨d.meta'.pow_const 2,1+2*B.C,by positivity,fun w hw => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hb w hw)⟩⟩

namespace Regular
variable {f g : Inputs d ι → ℝ}

theorem add (hf : Regular f) (hg : Regular g) : Regular (fun z => f z + g z) := by
  refine ⟨hf.measurable.add hg.measurable,fun t x =>
    (hf.continuous t x).add (hg.continuous t x),fun M => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bounded M
  obtain ⟨K,hK,k⟩ := hg.bounded M
  exact ⟨C+K,by positivity,fun z hz => (norm_add_le _ _).trans (add_le_add (h z hz) (k z hz))⟩

theorem mul (hf : Regular f) (hg : Regular g) : Regular (fun z => f z * g z) := by
  refine ⟨hf.measurable.mul hg.measurable,fun t x =>
    (hf.continuous t x).mul (hg.continuous t x),fun M => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bounded M
  obtain ⟨K,hK,k⟩ := hg.bounded M
  refine ⟨C*K,by positivity,fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h z hz) (k z hz) (norm_nonneg _) hC.le

theorem sqrt (hf : Regular f) : Regular (fun z => √(f z)) := by
  refine ⟨continuous_sqrt.measurable.comp hf.measurable,fun t x =>
    continuous_sqrt.comp (hf.continuous t x),fun M => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.bounded M
  refine ⟨√C,by positivity,fun z hz => ?_⟩
  rw [Real.norm_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_sqrt ((le_abs_self _).trans (h z hz))
end Regular

namespace Stage
variable (A : Stage P ι)

def law (z : Inputs d ι) := (volume.restrict d.I).tilted
  ((A.atTime z.1).exponent z.2.1 z.2.2)

instance (z : Inputs d ι) : IsProbabilityMeasure (A.law z) := by
  have : NeZero (volume.restrict d.I) := ⟨fun he => by
    have hw := d.isOpen.measure_pos (volume : Measure ℝ) ⟨d.left,d.segment (left_mem_Icc.mpr d.lt.le)⟩
    rw [← Measure.restrict_apply_univ,he] at hw
    simp at hw⟩
  exact isProbabilityMeasure_tilted ((A.atTime z.1).integrable_exp _ _)

theorem supported (z : Inputs d ι) : ∀ᵐ y ∂A.law z, y ∈ d.I :=
  (tilted_absolutelyContinuous _ _).ae_le (ae_restrict_mem d.isOpen.measurableSet)

theorem mean_law (f : Point → ℝ) (z : Inputs d ι) :
    A.mean f z = ∫ y, f (z.1,z.2.2,y) ∂A.law z := (integral_tilted _ _).symm

variable (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
include hL in
theorem law_integrable {f : Point → ℝ} (hf : Growth P f) (z : Inputs d ι) :
    Integrable (fun y => f (z.1,z.2.2,y)) (A.law z) := by
  let F := A.atTime z.1
  apply (integrable_tilted_iff (F.integrable_exp z.2.1 z.2.2) _).mpr
  refine ((A.mean_integrable hL hf z).mul_const (F.partition z.2.1 z.2.2)).congr ?_
  refine ae_of_all _ fun y => ?_
  simp only [u,smul_eq_mul,div_mul_eq_mul_div]
  exact mul_div_cancel_right₀ _ (F.partition_pos z.2.1 z.2.2).ne'

include hL in
theorem denominator_pos (B : Bounds P D) (z : Inputs d ι) : 0 < A.mean d.normalized z := by
  rw [mean_law]
  exact LSV.probability_positive_mean _ (A.law_integrable hL B.variance_growth.1 z)
    ((A.supported z).mono fun _ hy => div_pos
      (d.V_pos _ (Ioc_subset_Icc_self z.1.property) _ _ hy) (d.scale.positive _))

include hL in
theorem inverse_regular (B : Bounds P D) :
    Regular (fun z => (A.mean d.normalized z)⁻¹) := by
  have h := A.regular_mean hL B.variance_growth.1
  refine ⟨h.measurable.inv,fun t x => (h.continuous t x).inv₀
    (fun θ => (A.denominator_pos hL B (t,θ,x)).ne'),fun M => ?_⟩
  obtain ⟨C,hC,hb⟩ := (A.regular_mean hL B.variance_growth.2).bounded M
  refine ⟨C,hC,fun z hz => ?_⟩
  rw [Real.norm_of_nonneg (inv_pos.mpr (A.denominator_pos hL B z)).le]
  refine le_trans ?_ ((le_abs_self _).trans (hb z hz))
  rw [mean_law,mean_law]
  exact LSV.probability_inverse_mean_le _ (A.law_integrable hL B.variance_growth.1 z)
    ((A.supported z).mono fun _ hy => div_pos
      (d.V_pos _ (Ioc_subset_Icc_self z.1.property) _ _ hy) (d.scale.positive _))
    (A.law_integrable hL B.variance_growth.2 z)
end Stage
end
end LSV.Calibration.V5
