/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.GalerkinExistence
import LSV.Interval.LimitEquations

/-!
# Time dependent multipliers in the weak equation

A balance uses the occupation measure only on the past of each
endpoint. Neither absolute continuity of the joint curve in total
variation nor differentiability of any coefficient in time is needed.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

/-- An integrated identity at every time, including integrability of
all three quantities involved. -/
structure Balance (d : Model) (μ : ProbabilityMeasure (ℝ × ℝ))
    (C : ℝ → ProbabilityMeasure (ℝ × ℝ)) (m : Measure Point)
    (F A : Point → ℝ) : Prop where
  start : Integrable (fun z => F (0,z)) (μ : Measure (ℝ × ℝ))
  endpoint : ∀ t ∈ Icc 0 d.T, Integrable (fun z => F (t,z)) (C t : Measure (ℝ × ℝ))
  rate : Integrable A m
  identity : ∀ t ∈ Icc 0 d.T,
    (∫ z, F (t,z) ∂(C t : Measure (ℝ × ℝ))) - (∫ z, F (0,z) ∂(μ : Measure (ℝ × ℝ))) =
      ∫ w in Model.past t, A w ∂m

theorem weighted_integral_balance {a b : ℝ} (hab : a < b)
    {F g u v : ℝ → ℝ} (hi : IntegrableOn g (Icc a b))
    (he : ∀ t ∈ Icc a b, F t - F a = ∫ s in Ioc a t, g s)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt u (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    u t * F t - u a * F a = ∫ s in Ioc a t, v s * F s + u s * g s := by
  obtain ⟨hc,hf⟩ := integral_balance_regular hab.le hi he
  have hu : ContDiffOn ℝ 1 u (Icc a b) := by
    have hh := uniqueDiffOn_Icc hab
    refine (contDiffOn_one_iff_derivWithin hh).mpr
      ⟨fun s hs => (hd s hs).differentiableWithinAt, hv.congr fun s hs => ?_⟩
    exact (hd s hs).derivWithin (hh s hs)
  have hu' : AbsolutelyContinuousOnInterval u a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rwa [uIcc_of_le hab.le]
  have hs : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1,uIcc_of_le hab.le]
    exact Icc_subset_Icc_right ht.2
  rw [← (hu'.mono hs).integral_deriv_mul_eq_sub (hc.mono hs),intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  have hm := Measure.restrict_mono (show Ioc a t ⊆ Icc a b from
    fun _ h => ⟨h.1.le,h.2.trans ht.2⟩) (le_refl (volume : Measure ℝ))
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b))] at hf hm
  filter_upwards [ae_mono hm hf,ae_mono hm (ae_restrict_mem measurableSet_Ioo)] with s h₁ h₂
  rw [h₁.deriv,((hd s (Ioo_subset_Icc_self h₂)).hasDerivAt (Icc_mem_nhds h₂.1 h₂.2)).deriv]

theorem Model.time_product {f : Point → ℝ} {u : ℝ → ℝ} (d : Model) (p : Cylinder → ℝ)
    (hi : Integrable f (d.occupation p)) (hu : Measurable u) (hc : ContinuousOn u (Icc 0 d.T)) :
    Integrable (fun w => u w.1 * f w) (d.occupation p) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact hi.bdd_mul (hu.comp measurable_fst).aestronglyMeasurable
    ((d.occupation_domain p).mono fun _ hw => hK _ hw.1)

theorem compact_lift (φ : smoothCompactTests) {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {g : Ω → ℝ × ℝ} (hg : Measurable g) :
    Integrable (fun z => φ (g z)) ν := by
  obtain ⟨K,hK⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  exact Integrable.of_bound (φ.property.1.continuous.measurable.comp hg).aestronglyMeasurable
    K (ae_of_all _ fun _ => hK _)

theorem InteriorEquation.weighted [IsFiniteMeasure (d.occupation p)]
    (h : InteriorEquation P μ Q p C) (f : InteriorTest d) {u v : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hc : ContinuousOn v (Icc 0 d.T))
    (hd : ∀ s ∈ Icc 0 d.T, HasDerivWithinAt u (v s) (Icc 0 d.T) s) :
    Balance d μ C (d.occupation p) (fun w => u w.1 * f.φ w.2)
      (fun w => v w.1 * f.φ w.2 + u w.1 * f.action p w) := by
  obtain ⟨hi,hg,he⟩ := h.equation f
  have hm := f.φ.property.1.continuous.measurable
  have hj : Integrable (fun w => v w.1 * f.φ w.2 + u w.1 * f.action p w) (d.occupation p) :=
    (d.time_product p (compact_lift _ measurable_snd) hv hc).fun_add
      (d.time_product p hi hu fun s hs => (hd s hs).continuousWithinAt)
  have hh : Measurable (fun w : Point => v w.1 * f.φ w.2 + u w.1 * f.action p w) :=
    ((hv.comp measurable_fst).mul (hm.comp measurable_snd)).add
    ((hu.comp measurable_fst).mul (f.action_measurable h.measurable))
  obtain ⟨_,_,hint⟩ := d.disintegrate h.measurable h.nonnegative h.density hh hj
  have hhf (ν : ProbabilityMeasure (ℝ × ℝ)) :
      Integrable (fun z => f.φ z) (ν : Measure (ℝ × ℝ)) := compact_lift f.φ measurable_id
  refine ⟨(hhf μ).const_mul (u 0),fun t _ => (hhf (C t)).const_mul (u t),hj,fun t ht => ?_⟩
  have hf (s : ℝ) (hs : s ∈ Icc 0 d.T) :
      f.value (C s) - f.value (C 0) = ∫ z in Ioc 0 s, sliceAverage C (f.action p) z := by
    rw [h.initial,he s hs,add_sub_cancel_left]
  dsimp only
  rw [integral_const_mul,integral_const_mul,← hint _ ht]
  change u t * f.value (C t) - u 0 * f.value μ = _
  rw [← h.initial,weighted_integral_balance d.T_pos hg hf hd hc ht]
  obtain ⟨hfi,_,_⟩ := d.disintegrate h.measurable h.nonnegative h.density
    (f.action_measurable h.measurable) hi
  apply integral_congr_ae
  have hs : Ioc 0 t ⊆ Icc 0 d.T := fun _ h => ⟨h.1.le,h.2.trans ht.2⟩
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hfi] with s hsi
  simp only [sliceAverage,InteriorTest.value]
  rw [integral_add ((hhf (C s)).const_mul (v s)) (hsi.const_mul (u s)),
    integral_const_mul,integral_const_mul]

end
end LSV.Interval
