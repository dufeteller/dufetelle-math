/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ProjectionTerms

/-!
# The integrated weak price equation (40) on the common occupation base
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

open LSV.Interval (Balance DominatedLimit Point point measurable_point)
open Tensor (Regular generator)
open Young (R S draw)
variable {u f : ℝ → ℝ}

namespace Step
variable (V : Step D P μ n)


open FirstMoment.Projection (column)
abbrev slab (t : ℝ) := {z : ℝ × ℝ | z.1 ∈ Ioc 0 t}

theorem dates : ∀ᵐ z ∂base D P μ, z.1 ∈ Ioc 0 D.T := by
  unfold base Fisher.occupation
  exact Measure.ae_compProd_of_ae_fst _ measurableSet_Ioc (ae_restrict_mem measurableSet_Ioc)

theorem column_eq (u : ℝ → ℝ) (hf : Regular f) :
    ∀ᵐ z ∂base D P μ, (∫ y, generator D P V.h.p u f (point (z,y)) ∂V.kernel z) =
      column D P u f z (V.sample z) := by
  filter_upwards [V.graph_ae,dates] with z hz ht
  refine Eq.trans ?_ (Projection.raw_average D P u hf z (V.sample z) (V.admissible z))
  apply integral_congr_ae
  filter_upwards [(V.admissible z).1] with y hy
  exact Projection.raw_eq P u f (Ioc_subset_Icc_self ht) hy hz.2

theorem projected_int (hu : Regular u) (hf : Regular f) :
    Integrable (fun z => column D P u f z (V.sample z)) (base D P μ) := by
  have hh := (V.tensor hu hf).rate
  rw [V.occupation,integrable_map_measure (Tensor.generator_meas V.h hu hf.1).aestronglyMeasurable
    measurable_point.aemeasurable] at hh
  exact hh.integral_compProd.congr (V.column_eq u hf)

theorem projection (hu : Regular u) (hf : Regular f) (t : ℝ) :
    (∫ w in Model.past t, generator D P V.h.p u f w ∂(D.model P).occupation V.h.p) =
      ∫ z in slab t, column D P u f z (V.sample z) ∂base D P μ := by
  have hm : MeasurableSet (Model.past t) := measurable_fst measurableSet_Ioc
  have hs : MeasurableSet (slab t) := measurable_fst measurableSet_Ioc
  have hg := ((Tensor.generator_meas V.h hu hf.1).indicator hm).aestronglyMeasurable
    (μ := (base D P μ ⊗ₘ V.kernel).map point)
  have hh := (V.tensor hu hf).rate.indicator hm
  rw [V.occupation,integrable_map_measure hg measurable_point.aemeasurable] at hh
  rw [← integral_indicator hm,← integral_indicator hs,V.occupation,
    integral_map measurable_point.aemeasurable hg]
  refine (Measure.integral_compProd hh).trans (integral_congr_ae ?_)
  filter_upwards [V.column_eq u hf] with z hz
  by_cases h : z.1 ∈ Ioc 0 t
  · simpa only [Function.comp_apply,indicator,Model.past,slab,point,mem_ofPred_eq,h,ite_true]
      using hz
  simp only [Function.comp_apply,indicator,Model.past,slab,point,mem_ofPred_eq,h,ite_false,
    integral_const,smul_zero]

def trace (u f : ℝ → ℝ) (t : ℝ) :=
  ∫ w, u w.1*f w.2 ∂(V.law t : Measure (ℝ × ℝ))

theorem equation_forty (hu : Regular u) (hf : Regular f) (ht : t ∈ Icc 0 D.T) :
    V.trace u f t - V.trace u f 0 =
      ∫ z in slab t, column D P u f z (V.sample z) ∂base D P μ := by
  rw [← V.projection hu hf t]
  have hh := (V.tensor hu hf).identity t ht
  unfold trace law
  rw [V.h.start]
  exact hh

end Step

end FirstMoment

end
end LSV.Calibration.CIR
