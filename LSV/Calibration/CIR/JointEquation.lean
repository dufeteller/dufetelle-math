/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.JointGenerator

/-!
# Passage to the nonlinear joint equation at every date without assuming a density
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

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)


open V5.Tests (value continuous_value)
namespace Step
variable (V : Step D P μ n)

theorem conditional_action (φ : smoothCompactTests) :
    ∀ᵐ z ∂base D P μ, (∫ y, Physical.action D P V.h.p φ (point (z,y)) ∂V.kernel z) =
      Joint.generator D P φ z (V.sample z) := by
  filter_upwards [V.graph_ae,dates] with z hz ht
  refine Eq.trans ?_ (Joint.average D P φ z _ (V.admissible z))
  apply integral_congr_ae
  filter_upwards [(V.admissible z).1] with y hy
  exact Joint.raw_eq P φ (Ioc_subset_Icc_self ht) hy hz.2

theorem integrated_action (φ : smoothCompactTests) (t : ℝ) :
    (∫ w in Model.past t, Physical.action D P V.h.p φ w ∂(D.model P).occupation V.h.p) =
      ∫ z in slab t, Joint.generator D P φ z (V.sample z) ∂base D P μ := by
  have hm : MeasurableSet (Model.past t) := measurable_fst measurableSet_Ioc
  have hs : MeasurableSet (slab t) := measurable_fst measurableSet_Ioc
  have hg := ((Physical.action_measurable D P V.h.measurable φ).indicator hm).aestronglyMeasurable
    (μ := (base D P μ ⊗ₘ V.kernel).map point)
  have hh := (V.h.action_integrable φ).indicator hm
  rw [V.occupation,integrable_map_measure hg measurable_point.aemeasurable] at hh
  rw [← integral_indicator hm,← integral_indicator hs,V.occupation,
    integral_map measurable_point.aemeasurable hg]
  refine (Measure.integral_compProd hh).trans (integral_congr_ae ?_)
  filter_upwards [V.conditional_action φ] with z hz
  by_cases h : z.1 ∈ Ioc 0 t
  · simpa only [Function.comp_apply,indicator,Model.past,slab,point,mem_ofPred_eq,h,ite_true]
      using hz
  simp only [Function.comp_apply,indicator,Model.past,slab,point,mem_ofPred_eq,h,ite_false,
    integral_const,smul_zero]

theorem joint_balance (φ : smoothCompactTests) (ht : t ∈ Icc 0 D.T) :
    value φ (V.law t) = value φ (V.law 0) +
      ∫ z in slab t, Joint.generator D P φ z (V.sample z) ∂base D P μ := by
  rw [← V.integrated_action φ t,law,law,V.h.start]
  exact V.h.balance V.core φ ht

end Step

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

theorem generator_limit (φ : smoothCompactTests) :
    Tendsto (fun n => ∫ z, ‖Joint.generator D P φ z (L.observation n z) -
      Joint.generator D P φ z (L.point hi z)‖ ∂base D P μ) atTop (𝓝 0) :=
  L.strong_observable hi (Joint.stable D P φ)

theorem joint_balance (φ : smoothCompactTests) (ht : t ∈ Icc 0 D.T) :
    value φ (L.law t) = value φ μ +
      ∫ z in Step.slab t, Joint.generator D P φ z (L.point hi z) ∂base D P μ := by
  have he := (continuous_value φ).continuousAt.tendsto.comp (L.narrow t ht)
  have hb := (continuous_value φ).continuousAt.tendsto.comp
    (L.narrow 0 ⟨le_rfl,D.pos.le⟩)
  rw [L.start] at hb
  exact tendsto_nhds_unique (he.congr (fun n => (F (L.σ n)).joint_balance φ ht))
    (hb.add (L.set_observable hi (Joint.stable D P φ) (Step.slab t)))

end Young

end FirstMoment

end
end LSV.Calibration.CIR
