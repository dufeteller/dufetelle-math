/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarInteriorOccupation
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF

/-! Continuity and spatial primitives for cumulative laws on compact intervals. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV

/-- Left cumulative masses of a narrowly continuous curve are jointly Borel. -/
theorem scalar_leftDistribution_joint_measurable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) :
    Measurable (fun z : ℝ × ℝ => (q z.1 : Measure ℝ).real (Iio z.2)) := by
  let k := narrowContinuousKernel (fun z : ℝ × ℝ => q z.1) (hq.comp continuous_fst)
  let U := fun w : (ℝ × ℝ) × ℝ => (if w.2 < w.1.2 then 1 else 0 : ℝ≥0∞)
  have hU : Measurable U := measurable_const.ite
    (measurableSet_lt measurable_snd measurable_fst.snd) measurable_const
  have hm := hU.lintegral_kernel_prod_right' (κ := k)
  have h (z : ℝ × ℝ) : ∫⁻ y,U (z,y) ∂k z = (q z.1 : Measure ℝ) (Iio z.2) := by
    change (∫⁻ y,(Iio z.2).indicator (1 : ℝ → ℝ≥0∞) y ∂(q z.1 : Measure ℝ)) = _
    rw [lintegral_indicator measurableSet_Iio]
    change (∫⁻ y,(1 : ℝ≥0∞) ∂((q z.1 : Measure ℝ).restrict (Iio z.2))) = _
    rw [lintegral_one,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  simpa only [h,Measure.real] using hm.ennreal_toReal

private theorem ae_no_atoms_of_finite_measure (m : Measure ℝ) [IsFiniteMeasure m] :
    ∀ᵐ x ∂(volume : Measure ℝ), m {x} = 0 := by
  have h := Measure.countable_meas_level_set_pos₀ (μ := m)
    (g := fun x : ℝ => x) measurable_id.nullMeasurable
  have hc : Set.Countable { x | 0 < m {x} } := by
    simpa only [Set.ofPred_eq_eq_singleton] using h
  filter_upwards [hc.ae_notMem (volume : Measure ℝ)] with x hx
  exact le_antisymm (le_of_not_gt hx) zero_le

/-- The squared L² norm of a difference of cumulative laws is continuous
on each bounded interval, including times when the laws have atoms. -/
theorem scalar_leftDistribution_difference_energy_continuous
    (q p : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hp : Continuous p)
    (l r : ℝ) :
    Continuous (fun t => ∫ x in Ioc l r, ((q t : Measure ℝ).real (Iio x)-(p t : Measure ℝ).real (Iio x))^2) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · apply Eventually.of_forall
    intro u
    exact ((((scalar_leftDistribution_joint_measurable q hq).comp (measurable_const.prodMk measurable_id)).sub
      ((scalar_leftDistribution_joint_measurable p hp).comp (measurable_const.prodMk measurable_id))).pow_const
        2).aestronglyMeasurable
  · exact Eventually.of_forall (fun u => ae_of_all _ (fun x => by
      have hq₀ : 0 ≤ (q u : Measure ℝ).real (Iio x) := measureReal_nonneg
      have hp₀ : 0 ≤ (p u : Measure ℝ).real (Iio x) := measureReal_nonneg
      have hq₁ : (q u : Measure ℝ).real (Iio x) ≤ 1 := measureReal_le_one
      have hp₁ : (p u : Measure ℝ).real (Iio x) ≤ 1 := measureReal_le_one
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith only [sq_nonneg ((q u : Measure ℝ).real (Iio x)-(p u : Measure ℝ).real (Iio x) - 1),
        mul_nonneg (show 0 ≤ 1 - ((q u : Measure ℝ).real (Iio x)-(p u : Measure ℝ).real (Iio x)) by linarith)
          (show 0 ≤ 1 + ((q u : Measure ℝ).real (Iio x)-(p u : Measure ℝ).real (Iio x)) by linarith)]))
  · exact integrable_const 1
  · filter_upwards [ae_restrict_of_ae (ae_no_atoms_of_finite_measure (q t : Measure ℝ)),
      ae_restrict_of_ae (ae_no_atoms_of_finite_measure (p t : Measure ℝ))] with x hqx hpx
    have hc (v : ℝ → ProbabilityMeasure ℝ) (hv : Continuous v)
        (hx : (v t : Measure ℝ) {x} = 0) :
        Tendsto (fun u => (v u : Measure ℝ).real (Iio x)) (𝓝 t)
          (𝓝 ((v t : Measure ℝ).real (Iio x))) := by
      exact (ENNReal.continuousAt_toReal (measure_ne_top (v t : Measure ℝ) (Iio x))).tendsto.comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
          hv.continuousAt (by simpa only [frontier_Iio] using hx))
    exact ((hc q hq hqx).sub (hc p hp hpx)).pow 2

/-- On the interior of a compact interval the left cumulative mass is
its left endpoint mass plus the primitive of the interior density. -/
theorem scalar_leftDistribution_eq_rightPrimitive_of_interior_density
    (q : ProbabilityMeasure ℝ) {l r : ℝ}
    (p : ℝ → ℝ) (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x)
    (h : (q : Measure ℝ).restrict (Ioo l r) = volume.withDensity (fun x => ENNReal.ofReal (p x))) :
    ∀ x ∈ Ioo l r, (q : Measure ℝ).real (Iio x) =
      (q : Measure ℝ).real (Iio r) + ∫ y in x..r, -p y := by
  intro x hx
  have he : Ico x r =ᵐ[(volume : Measure ℝ)] Ioc x r :=
    Ico_ae_eq_Ioc
  have hs : (q : Measure ℝ) (Ico x r) = ∫⁻ y in Ico x r, ENNReal.ofReal (p y) := by
    have hh := congrArg (fun m : Measure ℝ => m (Ico x r)) h
    simpa only [Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (show Ico x r ⊆ Ioo l r from fun y hy => ⟨hx.1.trans_le hy.1,hy.2⟩),
      withDensity_apply _ measurableSet_Ico] using hh
  have hf : (∫⁻ y in Ico x r, ENNReal.ofReal (p y)) ≠ ∞ := by
    rw [← hs]
    exact measure_ne_top _ _
  have hi : IntegrableOn p (Ico x r) := by
    refine ⟨hp.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hp₀)]
    exact hf.lt_top
  have hd : Disjoint (Iio x) (Ico x r) :=
    disjoint_left.mpr (fun z hz₁ hz₂ => (not_lt_of_ge hz₂.1) hz₁)
  rw [← Iio_union_Ico_eq_Iio hx.2.le,measureReal_union (μ := (q : Measure ℝ)) hd measurableSet_Ico]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hx.2.le,
    setIntegral_congr_set he.symm]
  have hv := integral_eq_lintegral_of_nonneg_ae (ae_of_all (volume.restrict (Ico x r)) hp₀)
    hi.aestronglyMeasurable
  simp only [Measure.real] at *
  rw [hv,← hs]
  ring

/-- The left cumulative mass on the interior determines the whole law,
including the atoms at either endpoint. -/
theorem scalar_probability_eq_of_leftDistribution_ae
    (q p : ProbabilityMeasure ℝ) {l r : ℝ} (_hlr : l ≤ r)
    (hq : ∀ᵐ x ∂(q : Measure ℝ), x ∈ Icc l r)
    (hp : ∀ᵐ x ∂(p : Measure ℝ), x ∈ Icc l r)
    (he : ∀ᵐ x ∂volume.restrict (Ioc l r),
      (q : Measure ℝ).real (Iio x) = (p : Measure ℝ).real (Iio x)) :
    q = p := by
  have hLe (q p : ProbabilityMeasure ℝ)
      (hq : ∀ᵐ x ∂(q : Measure ℝ), x ∈ Icc l r)
      (hp : ∀ᵐ x ∂(p : Measure ℝ), x ∈ Icc l r)
      (he : ∀ᵐ x ∂volume.restrict (Ioc l r),
        (q : Measure ℝ).real (Iio x) = (p : Measure ℝ).real (Iio x)) (x y : ℝ) (hxy : x < y) :
      (q : Measure ℝ).real (Iic x) ≤ (p : Measure ℝ).real (Iic y) := by
    by_cases hxl : x < l
    · have hq₀ : (q : Measure ℝ) (Iic x) = 0 :=
        measure_eq_zero_iff_ae_notMem.mpr (hq.mono (fun z hz hzx => (not_le_of_gt hxl) (hz.1.trans hzx)))
      simp only [Measure.real,hq₀,ENNReal.toReal_zero,ENNReal.toReal_nonneg]
    by_cases hyr : r ≤ y
    · have hp₁ : (p : Measure ℝ) (Iic y) = 1 :=

        ((prob_compl_eq_zero_iff measurableSet_Iic).mp ·)
          (measure_eq_zero_iff_ae_notMem.mpr (hp.mono (fun z hz => by
            simpa only [mem_compl_iff,not_not,mem_Iic] using hz.2.trans hyr)))
      have he₁ : (p : Measure ℝ).real (Iic y) = 1 := by rw [Measure.real,hp₁,ENNReal.toReal_one]
      rw [he₁]
      exact measureReal_le_one
    · have hsub : Ioo x y ⊆ Ioc l r := fun z hz => ⟨(le_of_not_gt hxl).trans_lt hz.1,
        hz.2.le.trans (le_of_not_ge hyr)⟩
      have hh := ae_restrict_of_ae_restrict_of_subset hsub he
      have hex : ∃ z ∈ Ioo x y, (q : Measure ℝ).real (Iio z) = (p : Measure ℝ).real (Iio z) := by
        by_contra hn
        push Not at hn
        have hnone : ∀ᵐ z ∂volume.restrict (Ioo x y), False := by
          filter_upwards [hh,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo]
            with z hz hzI
          exact hn z hzI hz
        have hzero : (volume : Measure ℝ) (Ioo x y) = 0 := by
          rw [ae_iff] at hnone
          rw [show {a : ℝ | ¬False} = univ by ext; simp,
            Measure.restrict_apply MeasurableSet.univ,univ_inter] at hnone
          exact hnone
        rw [Real.volume_Ioo] at hzero
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' hzero
      obtain ⟨z,hz,hzE⟩ := hex
      exact (measureReal_mono (Iic_subset_Iio.mpr hz.1)).trans
        (hzE ▸ measureReal_mono (Iio_subset_Iic_iff.mpr hz.2.le))
  have hlim (q p : ProbabilityMeasure ℝ)
      (h : ∀ x y, x < y → (q : Measure ℝ).real (Iic x) ≤ (p : Measure ℝ).real (Iic y)) (x : ℝ) :
      (q : Measure ℝ).real (Iic x) ≤ (p : Measure ℝ).real (Iic x) := by
    rw [← ProbabilityTheory.cdf_eq_real (p : Measure ℝ) x]
    have hcont : Tendsto (ProbabilityTheory.cdf (p : Measure ℝ)) (𝓝[Ioi x] x)
        (𝓝 (ProbabilityTheory.cdf (p : Measure ℝ) x)) :=
      ((ProbabilityTheory.cdf (p : Measure ℝ)).right_continuous x).mono
        (Ioi_subset_Ici_self : Ioi x ⊆ Ici x)
    have hm : ∀ᶠ y in 𝓝[Ioi x] x, y ∈ Ioi x := self_mem_nhdsWithin
    exact ge_of_tendsto hcont (hm.mono (fun y hy => by
      rw [ProbabilityTheory.cdf_eq_real]
      exact h x y hy))
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_Iic
  intro x
  have hh := le_antisymm (hlim q p (hLe q p hq hp he) x)
    (hlim p q (hLe p q hp hq (he.mono (fun _ hx => hx.symm))) x)
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal hh


end LSV
