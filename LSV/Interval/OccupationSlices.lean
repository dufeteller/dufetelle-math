/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.OccupationGenerator

/-!
# Disintegration of the space-time estimates

Any integrable Borel field under the occupation measure gives an
integrable weak time rate under the recovered curve. The identity
also holds on every initial time interval, with the same null set
of exceptional time slices.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {p : Cylinder → ℝ} {pn : ℕ → Cylinder → ℝ}
  {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}

def sliceAverage (C : ℝ → ProbabilityMeasure (ℝ × ℝ)) (F : Point → ℝ) (s : ℝ) :=
  ∫ z, F (s,z) ∂(C s : Measure (ℝ × ℝ))

theorem Model.disintegrate (d : Model) (hp : Measurable p) (h₀ : ∀ z, 0 ≤ p z)
    (hlaw : ∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = d.sliceLaw p t)
    {F : Point → ℝ} (hm : Measurable F) (hi : Integrable F (d.occupation p)) :
    (∀ᵐ t ∂d.clock, Integrable (fun z => F (t,z)) (C t : Measure (ℝ × ℝ))) ∧
    IntegrableOn (sliceAverage C F) (Icc 0 d.T) ∧
    ∀ t ∈ Icc 0 d.T, (∫ s in Ioc 0 t, sliceAverage C F s) =
      ∫ w in Model.past t, F w ∂d.occupation p := by
  let G (z : Cylinder) := F (point z) * p z
  have hg : Integrable G d.cylinder := (d.integrable_occupation hp h₀ F hm).mp hi
  have he : sliceAverage C F =ᵐ[d.clock] d.total G := by
    filter_upwards [hlaw,d.slice_integrable hg] with t ht ht'
    rw [sliceAverage,ht,sliceLaw,integral_withDensity_ofReal _ _
      (slice_measurable hp t).aemeasurable (ae_of_all _ fun _ => h₀ _)]
    refine Eq.trans ?_ (integral_prod (slice G t) ht')
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm (slice p t z) (F (t,z)))
  refine ⟨?_,(d.total_integrable hg).congr he.symm,fun t ht => ?_⟩
  · filter_upwards [hlaw,d.slice_integrable hg] with t ht ht'
    rw [ht,sliceLaw,integrable_withDensity_iff_integrable_smul₀'
      (slice_measurable hp t).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine ht'.congr (ae_of_all _ fun z => ?_)
    have hz : 0 ≤ slice p t z := h₀ _
    simp only [ENNReal.toReal_ofReal hz,smul_eq_mul]
    exact mul_comm (F (t,z)) (slice p t z)
  · have hs : Ioc 0 t ⊆ Icc 0 d.T := fun _ h => ⟨h.1.le,h.2.trans ht.2⟩
    have hu : MeasurableSet (Model.past t) := measurable_fst measurableSet_Ioc
    rw [integral_congr_ae (ae_mono (Measure.restrict_mono hs le_rfl) he),
      d.total_integral hg ht,occupation,setIntegral_map hu hm.aestronglyMeasurable
      measurable_point.aemeasurable,restrict_withDensity (measurable_point hu),
      integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ h₀)]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm (F (point z)) (p z))

theorem DensityLimit.law_moment (H : DensityLimit P pn p) (B : Bounds P D)
    (hp : Measurable p) (h₀ : ∀ z, 0 ≤ p z)
    (hlaw : ∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = d.sliceLaw p t) :
    ∀ᵐ t ∂d.clock,
      Integrable (fun z => d.V (t,z)) (C t : Measure (ℝ × ℝ)) ∧
      Integrable (fun z => d.denominator p (t,z.1)) (C t : Measure (ℝ × ℝ)) ∧
      (fun z => d.denominator p (t,z.1)) =ᵐ[(C t : Measure (ℝ × ℝ))]
        (C t : Measure (ℝ × ℝ))[fun z => d.V (t,z) |
          MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] := by
  obtain ⟨_,_,_,_,hv⟩ := H.calibrated B
  filter_upwards [hlaw,d.slice_integrable H.strong.1,d.slice_integrable hv,
    ae_restrict_mem measurableSet_Icc] with t he hi hvi ht
  let v : ℝ × ℝ → ℝ := fun w => d.V (t,w)
  have hvm : Measurable v := d.mV.comp (measurable_const.prodMk measurable_id)
  have hpos : ∀ᵐ w ∂d.plane, Model.slice p t w ≠ 0 → 0 < v w :=
    (Measure.quasiMeasurePreserving_snd.ae d.ae_factor).mono fun _ hy _ => d.V_pos t ht _ _ hy
  have hi' : Integrable (fun w => v w * Model.slice p t w) d.plane := hvi
  have hn : ∀ w, 0 ≤ Model.slice p t w := fun _ => h₀ _
  have hh := Calibration.completedConditionalMoment_law_integrability_of_pos_on_support
    (Model.slice p t) v (Model.slice_measurable hp t) hvm hi hn hpos hi'
  rw [he]
  exact ⟨hh.1,hh.2,Calibration.completedConditionalMoment_condExp_of_pos_on_support
    (Model.slice p t) v (Model.slice_measurable hp t) hvm hi hn hpos hi'⟩

end
end LSV.Interval
