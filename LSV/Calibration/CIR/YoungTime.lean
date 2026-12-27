/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungTransfer

/-!
# Convergence of the laws on the full cylinder by integration in time
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)


abbrev dateKernel := narrowContinuousKernel L.law L.continuous
abbrev timesJoint := (D.model P).clock ⊗ₘ L.dateKernel
abbrev spaceTime := L.timesJoint.map cylinderPoint

theorem time_test {f : Cylinder → ℝ} (hm : Measurable f) (hi : Integrable f L.spaceTime) :
    (∫ z, f z ∂L.spaceTime) =
      ∫ t, ∫ w, f ((t,w.1),w.2) ∂(L.law t : Measure (ℝ × ℝ)) ∂(D.model P).clock := by
  rw [spaceTime,integral_map measurable_cylinderPoint.aemeasurable hm.aestronglyMeasurable]
  exact Measure.integral_compProd ((integrable_map_measure hm.aestronglyMeasurable
    measurable_cylinderPoint.aemeasurable).mp hi)

theorem spaceTime_limit (f : BoundedContinuousFunction Cylinder ℝ) :
    Tendsto (fun n => ∫ z, ∫ y, f (z,y) ∂(((F (L.σ n)).sample z).law : Measure ℝ)
      ∂base D P μ) atTop (𝓝 (∫ z, f z ∂L.spaceTime)) := by
  have he (n : ℕ) := (F (L.σ n)).transfer_eq (f := f)
    ((F _).h.density.1.mul_bdd f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm))
  simp_rw [he,L.time_test f.continuous.measurable (f.integrable _)]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun t => ?_) ?_
  · have hh := (F (L.σ n)).h.slices
    have hg := (F (L.σ n)).h.density.1.mul_bdd f.continuous.aestronglyMeasurable
      (ae_of_all _ f.norm_coe_le_norm)
    have hm := ((D.model P).total_integrable hg).aestronglyMeasurable
    refine hm.congr ?_
    filter_upwards [hh,(D.model P).slice_integrable hg] with t hs ht
    rw [Step.law,hs,Model.sliceLaw,integral_withDensity_ofReal _ _
      (Model.slice_measurable (F _).h.measurable t).aemeasurable (ae_of_all _ fun _ =>
      (F _).h.nonnegative _)]
    exact (integral_prod _ ht).symm
  · exact (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)).trans (by simp)
  filter_upwards [(D.model P).ae_clock] with t ht
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (L.narrow t (Ioc_subset_Icc_self ht))
    (f.compContinuous ⟨fun z => ((t,z.1),z.2),by fun_prop⟩)

end Young

end FirstMoment

end
end LSV.Calibration.CIR
