/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PathField
import LSV.Interval.PastEvent
import LSV.Interval.LinearOccupation
import LSV.PlanarPathOccupationL1

/-!
# Occupation of the physical path law

Restriction in path space and restriction of time to a subinterval
only decrease the occupation. This allows conditional testing with
the same absolute integrability estimates as for the original curve.
-/

open ProbabilityTheory
open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}


open Clock
variable {L : ProbabilityMeasure (Paths d.T)}

namespace InteriorEquation.PathLaw
variable {h : InteriorEquation P μ Q p C} (H : h.PathLaw L)

def sample (d : Model) (w : ℝ × Paths d.T) : Point :=
  (w.1,w.2 (scalarTimeClamp d.T d.T_pos.le w.1))

theorem sample_measurable (d : Model) : Measurable (sample d) := by
  unfold sample
  fun_prop

theorem sample_at (t : Icc (0:ℝ) d.T) (z : Paths d.T) :
    sample d (t.val,z) = (t.val,z t) := by
  have he : scalarTimeClamp d.T d.T_pos.le t.val = t :=
    Subtype.ext (scalarTimeClamp_value _ _ _ t.2)
  simp only [sample,he]

include H

theorem lives (t : Icc (0:ℝ) d.T) :
    ∀ᵐ z ∂(L : Measure (Paths d.T)), (z t).2 ∈ d.I := by
  apply (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable
    (measurable_snd d.isOpen.measurableSet)).mp
  rw [H.marginal]
  exact h.lives _ t.2

theorem occupation :
    (d.clock.prod (L : Measure (Paths d.T))).map (sample d) = d.occupation p := by
  let K := (Kernel.const ℝ (volume : Measure (ℝ × ℝ))).withDensity
    (fun t z => ENNReal.ofReal (d.extended p (t,z)))
  have hm : Measurable (Function.uncurry (fun t z => ENNReal.ofReal (d.extended p (t,z)))) :=
    (d.extended_measurable h.measurable).ennreal_ofReal
  have : IsSFiniteKernel K := Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)
  have he : narrowContinuousKernel (planarPathMarginal d.T d.T_pos.le L)
      (planarPathMarginal_continuous d.T d.T_pos.le L) =ᵐ[compactTimeMeasure d.T] K := by
    filter_upwards [h.density,ae_restrict_mem measurableSet_Icc] with t ht ht'
    change (planarPathMarginal d.T d.T_pos.le L (⟨t,ht'⟩ : Icc (0:ℝ) d.T).val :
      Measure (ℝ × ℝ)) = K t
    unfold K
    rw [planarPathMarginal_of_mem,ProbabilityMeasure.toMeasure_map,H.marginal,
      Kernel.withDensity_apply _ hm t]
    exact ht.trans (d.sliceLaw_extended p t)
  refine (planarPathOccupation_eq_map d.T d.T_pos.le L).symm.trans ?_
  rw [Measure.compProd_congr he]
  unfold K
  rw [Measure.compProd_withDensity hm,Measure.compProd_const,d.occupation_extended h.measurable]
  rfl

theorem pull_integrable {g : Point → ℝ} (hm : Measurable g)
    (hi : Integrable g (d.occupation p)) :
    Integrable (g ∘ sample d) (d.clock.prod (L : Measure (Paths d.T))) := by
  rw [← H.occupation] at hi
  exact (integrable_map_measure hm.aestronglyMeasurable (sample_measurable d).aemeasurable).mp hi

omit H in
theorem segment (s t : Icc (0:ℝ) d.T) :
    volume.restrict (Ioc s.val t.val) ≤ d.clock :=
  Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc s.2.1 t.2.2)) le_rfl

def event (H : h.PathLaw L) (s t : Icc (0:ℝ) d.T) (A : Set (Paths d.T)) :
    PastEvent d p C s.val t.val where
  left := ((L : Measure (Paths d.T)).restrict A).map (fun z => z s)
  right := ((L : Measure (Paths d.T)).restrict A).map (fun z => z t)
  middle := ((volume.restrict (Ioc s.val t.val)).prod
    ((L : Measure (Paths d.T)).restrict A)).map (sample d)
  start := s.property
  stop := t.property
  left_le := (Measure.map_mono Measure.restrict_le_self (ContinuousMap.measurable_eval s)).trans_eq
    (H.marginal s)
  right_le := (Measure.map_mono Measure.restrict_le_self (ContinuousMap.measurable_eval t)).trans_eq
    (H.marginal t)
  middle_le := (Measure.map_mono (Measure.prod_mono (segment s t) Measure.restrict_le_self)
    (sample_measurable d)).trans_eq H.occupation

end InteriorEquation.PathLaw
end
end LSV.Interval
