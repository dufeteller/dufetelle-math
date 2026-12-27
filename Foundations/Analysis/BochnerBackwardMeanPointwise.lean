/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerBackwardMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Almost-everywhere representatives for backward Bochner means. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem integralIocLp_backwardShiftLp {f : ℝ → E} (hf : MemLp f 2 volume)
    (a b r : ℝ) : integralIocLp a b (backwardShiftLp (hf.toLp f) r) =
      ∫ t in Ioc a b, f (t-r) := by
  rw [integralIocLp_apply]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  have mp := measurePreserving_sub_right volume r
  filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) mp,
    mp.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp] with t h₀ h₁
  change backwardShiftLp (hf.toLp f) r t = hf.toLp f (t-r) at h₀
  exact h₀.trans h₁

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integrable_backwardShift_on_intervals {f : ℝ → E}
    (mf : StronglyMeasurable f) (hf : MemLp f 2 volume) (a b h : ℝ) :
    Integrable (fun z : ℝ × ℝ => f (z.2-z.1))
      ((volume.restrict (Ioc 0 h)).prod (volume.restrict (Ioc a b))) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 h)
  let η : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have : IsFiniteMeasure η := ⟨by simp [η]⟩
  apply (integrable_prod_iff ((mf.comp_measurable (measurable_snd.sub measurable_fst)).aestronglyMeasurable)).2
  constructor
  · exact ae_of_all _ fun r =>
      ((hf.comp_measurePreserving (measurePreserving_sub_right volume r)).mono_measure
        Measure.restrict_le_self).integrable (by norm_num)
  · change Integrable (fun r : ℝ => ∫ t in Ioc a b, ‖f (t-r)‖) μ
    rw [← funext (integralIocLp_backwardShiftLp hf.norm a b)]
    exact ((integralIocLp (E := ℝ) a b).continuous.comp
      (continuous_backwardShiftLp (hf.norm.toLp (fun t => ‖f t‖)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The Bochner mean of the translates agrees almost everywhere with the
moving interval average of any strongly measurable representative. -/
theorem backwardMeanLp_ae {f : ℝ → E} (mf : StronglyMeasurable f)
    (hf : MemLp f 2 volume) {h : ℝ} (hh : 0 < h) :
    backwardMeanLp (hf.toLp f) h =ᵐ[volume] fun t => h⁻¹ • (∫ s in t-h..t, f s) := by
  let Q := backwardMeanLp (hf.toLp f) h
  let F (t : ℝ) := h⁻¹ • (∫ s in t-h..t, f s)
  have hLoc := hf.locallyIntegrable (by norm_num)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr ((hLoc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hCont : Continuous F := by
    let P (t : ℝ) := ∫ s in 0..t, f s
    have hP : Continuous P := intervalIntegral.continuous_primitive hi 0
    have he (t : ℝ) : F t = h⁻¹ • (P t-P (t-h)) := by
      rw [intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 (t-h))]
    rw [funext he]
    exact continuous_const.smul (hP.sub (hP.comp (continuous_id.sub continuous_const)))
  have hSet (a b : ℝ) : (∫ t in Ioc a b, Q t) = ∫ t in Ioc a b, F t := by
    rw [← integralIocLp_apply a b Q]
    change integralIocLp a b (h⁻¹ • (∫ r in 0..h, backwardShiftLp (hf.toLp f) r)) = _
    rw [map_smul, ← (integralIocLp a b).intervalIntegral_comp_comm
      ((continuous_backwardShiftLp (hf.toLp f)).intervalIntegrable _ _), intervalIntegral.integral_of_le hh.le]
    simp_rw [integralIocLp_backwardShiftLp hf a b]
    rw [integral_integral_swap (f := fun r t : ℝ => f (t-r))
      (integrable_backwardShift_on_intervals mf hf a b h)]
    rw [← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      change h⁻¹ • (∫ r in Ioc 0 h, f (t-r)) = h⁻¹ • (∫ s in t-h..t, f s)
      rw [← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_comp_sub_left, sub_zero]
  have hPrim : (fun t => ∫ s in 0..t, Q s) = fun t => ∫ s in 0..t, F s := by
    funext t
    rcases le_total 0 t with ht | ht
    · simpa only [intervalIntegral.integral_of_le ht] using hSet 0 t
    · simp only [intervalIntegral.integral_of_ge ht, hSet t 0]
  have hQ : LocallyIntegrable (Q : ℝ → E) volume := (Lp.memLp Q).locallyIntegrable (by norm_num)
  have hF : LocallyIntegrable F volume := hCont.locallyIntegrable
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hQ, LocallyIntegrable.ae_hasDerivAt_integral hF] with t eQ eF
  have e := eQ 0
  rw [hPrim] at e
  exact e.unique (eF 0)

end DufetelleMath.Analysis
