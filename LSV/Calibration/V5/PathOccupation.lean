/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PathLaw
import LSV.Interval.PathOccupation
import LSV.Interval.RestrictedGenerator

/-!
# Occupation and restrictions of the calibrated path law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}


open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (PastEvent compact_lift)
variable {L : ProbabilityMeasure (Paths d.T)}

namespace Equation.PathLaw
variable {h : Equation H B μ Q p C} (W₀ : h.PathLaw L)

def sample (d : Data) (w : ℝ × Paths d.T) : Point :=
  (w.1,w.2 (scalarTimeClamp d.T d.T_pos.le w.1))

theorem sample_measurable (d : Data) : Measurable (sample d) := by
  unfold sample
  fun_prop

theorem sample_at (t : Icc (0:ℝ) d.T) (z : Paths d.T) :
    sample d (t.val,z) = (t.val,z t) := by
  have he : scalarTimeClamp d.T d.T_pos.le t.val = t :=
    Subtype.ext (scalarTimeClamp_value _ _ _ t.2)
  simp only [sample,he]

include W₀

theorem lives (t : Icc (0:ℝ) d.T) :
    ∀ᵐ z ∂(L : Measure (Paths d.T)), (z t).2 ∈ d.I := by
  apply (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable
    (measurable_snd d.isOpen.measurableSet)).mp
  rw [W₀.marginal]
  exact h.lives _

theorem occupation :
    (d.scalarModel.clock.prod (L : Measure (Paths d.T))).map (sample d) = d.scalarModel.occupation p := by
  let K := (Kernel.const ℝ (volume : Measure (ℝ × ℝ))).withDensity
    (fun t z => ENNReal.ofReal (d.scalarModel.extended p (t,z)))
  have hm : Measurable (Function.uncurry (fun t z => ENNReal.ofReal (d.scalarModel.extended p (t,z)))) :=
    (d.scalarModel.extended_measurable h.measurable).ennreal_ofReal
  have : IsSFiniteKernel K := Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)
  have he : narrowContinuousKernel (planarPathMarginal d.T d.T_pos.le L)
      (planarPathMarginal_continuous d.T d.T_pos.le L) =ᵐ[compactTimeMeasure d.T] K := by
    filter_upwards [h.slices,ae_restrict_mem measurableSet_Icc] with t ht ht'
    change (planarPathMarginal d.T d.T_pos.le L (⟨t,ht'⟩ : Icc (0:ℝ) d.T).val :
      Measure (ℝ × ℝ)) = K t
    unfold K
    rw [planarPathMarginal_of_mem,ProbabilityMeasure.toMeasure_map,W₀.marginal,
      Kernel.withDensity_apply _ hm t]
    exact ht.trans (d.scalarModel.sliceLaw_extended p t)
  refine (planarPathOccupation_eq_map d.T d.T_pos.le L).symm.trans ?_
  rw [Measure.compProd_congr he]
  unfold K
  rw [Measure.compProd_withDensity hm,Measure.compProd_const,d.scalarModel.occupation_extended h.measurable]
  rfl

theorem pull_integrable {g : Point → ℝ} (hm : Measurable g)
    (hi : Integrable g (d.scalarModel.occupation p)) :
    Integrable (g ∘ sample d) (d.scalarModel.clock.prod (L : Measure (Paths d.T))) := by
  rw [← W₀.occupation] at hi
  exact (integrable_map_measure hm.aestronglyMeasurable (sample_measurable d).aemeasurable).mp hi

omit W₀ in
theorem segment (s t : Icc (0:ℝ) d.T) :
    volume.restrict (Ioc s.val t.val) ≤ d.scalarModel.clock :=
  Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc s.2.1 t.2.2)) le_rfl

def event (W₀ : h.PathLaw L) (s t : Icc (0:ℝ) d.T) (A : Set (Paths d.T)) :
    PastEvent d.scalarModel p C s.val t.val where
  left := ((L : Measure (Paths d.T)).restrict A).map (fun z => z s)
  right := ((L : Measure (Paths d.T)).restrict A).map (fun z => z t)
  middle := ((volume.restrict (Ioc s.val t.val)).prod
    ((L : Measure (Paths d.T)).restrict A)).map (sample d)
  start := s.property
  stop := t.property
  left_le := (Measure.map_mono Measure.restrict_le_self (ContinuousMap.measurable_eval s)).trans_eq
    (W₀.marginal s)
  right_le := (Measure.map_mono Measure.restrict_le_self (ContinuousMap.measurable_eval t)).trans_eq
    (W₀.marginal t)
  middle_le := (Measure.map_mono (Measure.prod_mono (segment s t) Measure.restrict_le_self)
    (sample_measurable d)).trans_eq W₀.occupation

end Equation.PathLaw
end
end LSV.Calibration.V5
