/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.InverseMomentAveraging
import Foundations.Probability.FiniteMomentsAlgebra
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Moment bounds for nonnegative time averages. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Probability

/-- A nonnegative process inherits its uniform slice moments after
averaging against any finite nonzero deterministic measure. -/
theorem integral_rpow_average_le {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure I) [IsFiniteMeasure ν] [NeZero ν]
    (V : I → Ω → ℝ) (hV : Measurable (Function.uncurry V)) (hPos : ∀ t ω, 0 ≤ V t ω)
    (hVi : Integrable (Function.uncurry V) (ν.prod μ)) {q M : ℝ} (hq : 1 ≤ q)
    (hSlice : ∀ᵐ t ∂ν, Integrable (fun ω => (V t ω)^q) μ ∧ (∫ ω,(V t ω)^q ∂μ) ≤ M) :
    let H := fun ω => (∫ t,V t ω ∂ν)/ν.real univ
    Integrable (fun ω => (H ω)^q) μ ∧ (∫ ω,(H ω)^q ∂μ) ≤ M := by
  let Δ := ν.real univ
  let H := fun ω => (∫ t, V t ω ∂ν)/Δ
  let Q := fun t ω => (V t ω)^q
  have hΔ : 0 < Δ := ENNReal.toReal_pos (Measure.measure_univ_pos.mpr (NeZero.ne ν)).ne' (measure_ne_top ν _)
  have hQM : Measurable (Function.uncurry Q) := hV.pow_const _
  have hQ₀ (t : I) (ω : Ω) : 0 ≤ Q t ω := Real.rpow_nonneg (hPos t ω) _
  have hQ : Integrable (Function.uncurry Q) (ν.prod μ) := by
    apply (integrable_prod_iff hQM.aestronglyMeasurable).2
    refine ⟨hSlice.mono fun _ h => h.1,?_⟩
    apply (integrable_const M).mono' hQM.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hSlice] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (integral_congr_ae (ae_of_all _ fun ω => Real.norm_of_nonneg (hQ₀ t ω))).le.trans ht.2
  have hPathI := ((integrable_prod_iff' hV.aestronglyMeasurable).1 hVi).1
  have hPathQ := ((integrable_prod_iff' hQM.aestronglyMeasurable).1 hQ).1
  have hH : ∀ᵐ ω ∂μ, (H ω)^q ≤ (∫ t,Q t ω ∂ν)/Δ := by
    filter_upwards [hPathI,hPathQ] with ω hi hqi
    have hJ := (convexOn_rpow hq).map_average_le
      ((Real.continuous_rpow_const (by linarith : 0 ≤ q)).continuousOn)
      isClosed_Ici
      (ae_of_all _ fun t => hPos t ω) hi hqi
    simpa only [H,Q,Δ,average_eq,
      smul_eq_mul,div_eq_mul_inv,mul_comm] using hJ
  have hHM : Measurable H :=
    (hV.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable.div_const Δ
  have hQI : Integrable (fun ω => (∫ t,Q t ω ∂ν)/Δ) μ := hQ.integral_prod_right.div_const _
  have hHI : Integrable (fun ω => (H ω)^q) μ := hQI.mono' (hHM.pow_const _).aestronglyMeasurable (by
    filter_upwards [hH] with ω hw
    have hnn : 0 ≤ H ω := div_nonneg (integral_nonneg (fun t => hPos t ω)) hΔ.le
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)])
  have hM : (∫ t, ∫ ω,Q t ω ∂μ ∂ν) ≤ Δ*M := by
    have hi := integral_mono_ae hQ.integral_prod_left (integrable_const M) (hSlice.mono fun _ h => h.2)
    simpa only [Function.uncurry,integral_const,Δ,smul_eq_mul] using hi
  have hB : (∫ ω,(H ω)^q ∂μ) ≤ M := by
    refine (integral_mono_ae hHI hQI hH).trans ?_
    rw [integral_div,← integral_integral_swap hQ]
    exact (div_le_iff₀ hΔ).2 (hM.trans_eq (mul_comm _ _))
  exact ⟨hHI,hB⟩

/-- Jensen and Fubini transfer a uniform moment bound on the slices of
a nonnegative process to its pathwise time average. -/
theorem integral_rpow_interval_average_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a < b)
    (V : ℝ → Ω → ℝ) (hV : Measurable (Function.uncurry V)) (hPos : ∀ t ω, 0 ≤ V t ω)
    (hVi : Integrable (Function.uncurry V) ((volume.restrict (Ioc a b)).prod μ))
    {q M : ℝ} (hq : 1 ≤ q)
    (hSlice : ∀ᵐ t ∂volume.restrict (Ioc a b),
      Integrable (fun ω => (V t ω)^q) μ ∧ (∫ ω, (V t ω)^q ∂μ) ≤ M) :
    let H := fun ω => (∫ t in a..b, V t ω)/(b-a)
    Integrable (fun ω => (H ω)^q) μ ∧ (∫ ω,(H ω)^q ∂μ) ≤ M := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  have hν₀ : ν ≠ 0 := by
    apply Measure.measure_univ_pos.mp
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have : NeZero ν := ⟨hν₀⟩
  have hν : ν.real univ = b-a := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have h := integral_rpow_average_le μ ν V hV hPos hVi hq hSlice
  simpa only [hν,ν,intervalIntegral.integral_of_le hab.le] using h

/-- Weighting a nonnegative process by an integrable deterministic
function preserves its uniform slice moments, with the total weight as
the scale. The zero-weight case is included. -/
theorem integral_rpow_weighted_occupation_le {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure I) (w : I → ℝ)
    (hwM : Measurable w) (hw : Integrable w ν) (hw₀ : ∀ t, 0 ≤ w t)
    (V : I → Ω → ℝ) (hV : Measurable (Function.uncurry V)) (hPos : ∀ t ω, 0 ≤ V t ω)
    {m q M : ℝ} (hq : 1 ≤ q)
    (hMean : ∀ᵐ t ∂ν, Integrable (V t) μ ∧ (∫ ω,V t ω ∂μ) ≤ m)
    (hSlice : ∀ᵐ t ∂ν, Integrable (fun ω => (V t ω)^q) μ ∧ (∫ ω,(V t ω)^q ∂μ) ≤ M) :
    let Z := fun ω => ∫ t,w t*V t ω ∂ν
    Integrable (fun ω => (Z ω)^q) μ ∧ (∫ ω,(Z ω)^q ∂μ) ≤ (∫ t,w t ∂ν)^q*M := by
  intro Z
  let W := ∫ t,w t ∂ν
  let weighted := ν.withDensity (ENNReal.ofReal ∘ w)
  have hW : 0 ≤ W := integral_nonneg hw₀
  have hWeightMass : (∫⁻ t, ENNReal.ofReal (w t) ∂ν) = ENNReal.ofReal W :=
    (ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ hw₀)).symm
  have : IsFiniteMeasure weighted := isFiniteMeasure_withDensity (hWeightMass.trans_ne ENNReal.ofReal_ne_top)
  have hMass : weighted Set.univ = ENNReal.ofReal W := by
    rw [show weighted = ν.withDensity (ENNReal.ofReal ∘ w) from rfl,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact hWeightMass
  have hRealMass : weighted.real Set.univ = W := by
    rw [measureReal_def,hMass,ENNReal.toReal_ofReal hW]
  have hZ (ω : Ω) : (∫ t,V t ω ∂weighted) = Z ω := by
    rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hwM)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun t => by
      simp only [Function.comp_apply,ENNReal.toReal_ofReal (hw₀ t),smul_eq_mul])
  change Integrable (fun ω => (Z ω)^q) μ ∧ _ ≤ W^q*M
  rcases eq_or_lt_of_le hW with hZero | hPosW
  · have hWeightedZero : weighted = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [hMass,← hZero,ENNReal.ofReal_zero]
    have hZZ (ω : Ω) : Z ω = 0 := by rw [← hZ,hWeightedZero,integral_zero_measure]
    simp only [hZZ,← hZero,Real.zero_rpow ((zero_lt_one.trans_le hq).ne'),zero_mul,
      integral_zero,le_refl]
    exact ⟨integrable_const (0 : ℝ),trivial⟩
  · have : NeZero weighted := ⟨Measure.measure_univ_pos.mp (hMass.symm ▸ ENNReal.ofReal_pos.mpr hPosW)⟩
    have hac := withDensity_absolutelyContinuous ν (ENNReal.ofReal ∘ w)
    have hAvgV : Integrable (Function.uncurry V) (weighted.prod μ) := by
      have hm : ∀ᵐ t ∂weighted, Integrable (V t) μ ∧ (∫ ω,V t ω ∂μ) ≤ m := hac.ae_le hMean
      apply (integrable_prod_iff hV.aestronglyMeasurable).2
      refine ⟨hm.mono (fun _ h => h.1),?_⟩
      apply (integrable_const m).mono' hV.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      filter_upwards [hm] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact (integral_congr_ae (ae_of_all _ fun ω => Real.norm_of_nonneg (hPos t ω))).le.trans ht.2
    obtain ⟨hI,hB⟩ := integral_rpow_average_le μ weighted V hV hPos hAvgV hq (hac.ae_le hSlice)
    dsimp only at hI hB
    simp_rw [hZ,hRealMass] at hI hB
    have hZ₀ (ω : Ω) : 0 ≤ Z ω := by
      rw [← hZ]
      exact integral_nonneg (fun t => hPos t ω)
    have he (ω : Ω) : (Z ω)^q = W^q*(Z ω/W)^q := by
      rw [← Real.mul_rpow hW (div_nonneg (hZ₀ ω) hW),mul_div_cancel₀ _ hPosW.ne']
    simp_rw [he]
    exact ⟨hI.const_mul _,by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hW _)⟩

/-- All finite moments of uniform time slices give all finite moments
of the accumulated occupation, including orders below one. -/
theorem occupation_integral_all_finite_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (V : ℝ → Ω → ℝ)
    (hV : Measurable (Function.uncurry V)) (hPos : ∀ t z, 0 ≤ V t z)
    (hVi : Integrable (Function.uncurry V) ((volume.restrict (Ioc a b)).prod μ))
    (hSlice : ∀ r : ℝ, 1 ≤ r → ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Ioc a b),
      Integrable (fun z => (V t z)^r) μ ∧ (∫ z,(V t z)^r ∂μ) ≤ M) :
    HasAllFiniteMoments μ (fun z => ∫ t in a..b,V t z) := by
  intro p hp
  let r := max 1 p.toReal
  let occupation := fun z => ∫ t in a..b,V t z
  let average := fun z => occupation z/(b-a)
  have hR : 1 ≤ r := le_max_left _ _
  have hr₀ : 0 < r := zero_lt_one.trans_le hR
  have havg₀ (z : Ω) : 0 ≤ average z :=
    div_nonneg (intervalIntegral.integral_nonneg_of_forall hab.le (fun t => hPos t z)) (sub_nonneg.mpr hab.le)
  have hMeas : Measurable occupation := by
    simp_rw [occupation,intervalIntegral.integral_of_le hab.le]
    exact (hV.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨M,hSl⟩ := hSlice r hR
  have hJ := (integral_rpow_interval_average_le μ hab V hV hPos hVi hR hSl).1
  have hAvg : MemLp average (ENNReal.ofReal r) μ := by
    apply (integrable_norm_rpow_iff (hMeas.div_const _).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr₀).ne' ENNReal.ofReal_ne_top).mp
    have hm (z : Ω) : ‖average z‖ = average z := Real.norm_of_nonneg (havg₀ z)
    change Integrable (fun z => ‖average z‖^(ENNReal.ofReal r).toReal) μ
    simpa only [ENNReal.toReal_ofReal hr₀.le,hm] using hJ
  have hAvgP : MemLp average p μ :=
    hAvg.mono_exponent (by rw [← ENNReal.ofReal_toReal hp]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have he : (fun z => (b-a)*average z) = occupation := by
    funext z
    dsimp only [average]
    field_simp [(sub_pos.mpr hab).ne']
  change MemLp occupation p μ
  rw [← he]
  exact hAvgP.const_mul _

/-- Taking a square root of a nonnegative field preserves finite
moments. This includes the quadratic occupation clock. -/
theorem HasAllFiniteMoments.sqrt_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : HasAllFiniteMoments μ f) (h₀ : ∀ᵐ z ∂μ, 0 ≤ f z) :
    HasAllFiniteMoments μ (fun z => Real.sqrt (f z)) := by
  intro p hp
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable (hf p hp).aestronglyMeasurable
  apply (((HasAllFiniteMoments.const 1).add hf) p hp).mono' hm
  filter_upwards [h₀] with z hz
  change ‖Real.sqrt (f z)‖ ≤ 1+f z
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (f z)]

end DufetelleMath.Probability
