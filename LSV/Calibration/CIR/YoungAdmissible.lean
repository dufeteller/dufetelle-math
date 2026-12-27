/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungLoss

/-!
# Admissible conditional laws and integrable barycentres almost everywhere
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


theorem supported : ∀ᵐ z ∂L.spaceTime, 0 < z.2 := by
  rw [spaceTime,ae_map_iff measurable_cylinderPoint.aemeasurable (by measurability)]
  apply (Measure.ae_compProd_iff (by unfold cylinderPoint; measurability)).mpr
  filter_upwards [(D.model P).ae_clock] with t ht
  exact L.toNarrow.positive ht

theorem integrable (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    Integrable Prod.snd L.spaceTime := by
  rw [spaceTime,integrable_map_measure measurable_snd.aestronglyMeasurable
    measurable_cylinderPoint.aemeasurable]
  change Integrable (fun p : ℝ × ℝ × ℝ => p.2.2) L.timesJoint
  refine (Measure.integrable_compProd_iff (by fun_prop)).mpr ⟨?_,?_⟩
  · filter_upwards [(D.model P).ae_clock] with t ht
    exact (L.toNarrow.first hi (Ioc_subset_Icc_self ht)).1
  let f (t : ℝ) := P.θ + ((∫ z, z.2 ∂(μ : Measure (ℝ × ℝ)))-P.θ)*P.d t
  have hc : Continuous f := by unfold f Parameters.d; fun_prop
  refine (hc.continuousOn.integrableOn_Icc (a := 0) (b := D.T)).congr ?_
  filter_upwards [(D.model P).ae_clock] with t ht
  refine (L.toNarrow.first hi (Ioc_subset_Icc_self ht)).2.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [L.lives t] with w hw
  exact (Real.norm_of_nonneg hw).symm

theorem conditional_int (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∀ᵐ z ∂base D P μ, Integrable id (L.barycentre z) := by
  have hh := L.integrable hi
  rw [← L.barycentre_eq] at hh
  exact ((Measure.integrable_compProd_iff measurable_snd.aestronglyMeasurable).mp hh).1

theorem positive :
    ∀ᵐ z ∂base D P μ, ∀ᵐ a ∂L.Y z, Rigidity.Lives (draw a) := by
  have hh := L.supported
  rw [← L.barycentre_eq] at hh
  filter_upwards [Measure.ae_ae_of_ae_compProd hh] with z hz
  have h : Rigidity.Lives (L.barycentre z) := hz
  rw [barycentre,Kernel.comp_apply] at h
  exact (Measure.ae_comp_iff (by measurability)).mp h

theorem admissible (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∀ᵐ z ∂base D P μ, ∀ᵐ a ∂L.Y z, Rigidity.Admissible a.state := by
  filter_upwards [L.positive,L.no_loss hi] with z hz he
  filter_upwards [hz,he] with a ha hm
  have hh : (fun y => |y|) =ᵐ[(a.law : Measure ℝ)] id := ha.mono fun y hy => abs_of_pos hy
  exact ⟨ha,a.finite.1.congr hh,hm.trans (integral_congr_ae hh)⟩

theorem mean_integrable (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∀ᵐ z ∂base D P μ, Integrable Sample.mean (L.Y z) := by
  filter_upwards [L.admissible hi,L.conditional_int hi] with z hz ha
  exact ha.integral_comp.congr (hz.mono fun a h => h.2.2.symm)

end Young

end FirstMoment

end
end LSV.Calibration.CIR
