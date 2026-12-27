/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungPoint

/-!
# Testing the selected Young limit against distances to simple functions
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

variable {g : Sample → ℝ} {w : ℝ × ℝ → ℝ}

open FirstMoment.Projection (timesId timesId_regular multiplier mixed)
variable {f : ℝ → ℝ}

open Tensor (Regular)
open Compensation (Site times past)
open FirstMoment.Projection (v reaction reaction_regular)
variable {u : ℝ → ℝ} {a : ℝ}

variable (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

local instance : MetricSpace Sample := TopologicalSpace.metrizableSpaceMetric _


def boundedDist (x y : Sample) := min 1 (dist x y)

theorem boundedDist_cont : Continuous (Function.uncurry boundedDist) :=
  continuous_const.min (continuous_fst.dist continuous_snd)

theorem boundedDist_nonneg (x y : Sample) : 0 ≤ boundedDist x y := le_min zero_le_one dist_nonneg
theorem boundedDist_bound (x y : Sample) : ‖boundedDist x y‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (boundedDist_nonneg x y)]
  exact min_le_left _ _

theorem boundedDist_triangle (x y z : Sample) : boundedDist x z ≤ boundedDist x y + boundedDist y z := by
  by_cases hx : 1 ≤ dist x y
  · rw [show boundedDist x y = 1 from min_eq_left hx]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (boundedDist_nonneg y z))
  by_cases hy : 1 ≤ dist y z
  · rw [show boundedDist y z = 1 from min_eq_left hy]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (boundedDist_nonneg x y))
  rw [boundedDist,boundedDist,boundedDist,min_eq_right (not_le.mp hx).le,min_eq_right (not_le.mp hy).le]
  exact (min_le_right _ _).trans (dist_triangle ..)

def toSample (y : Sample) : BoundedContinuousFunction Sample ℝ :=
  .mkOfBound ⟨fun x => boundedDist x y,continuous_const.min (continuous_id.dist continuous_const)⟩
    (1+1) (fun x z => (dist_le_norm_add_norm ..).trans (add_le_add (boundedDist_bound x y) (boundedDist_bound z y)))

variable {k j : Site → Sample} {β : Measure Site} [IsFiniteMeasure β]

theorem boundedDist_int (hk : Measurable k) (hj : Measurable j) :
    Integrable (fun z => boundedDist (k z) (j z)) β :=
  Integrable.of_bound (boundedDist_cont.measurable.comp (hk.prodMk hj)).aestronglyMeasurable 1
    (ae_of_all _ fun _ => boundedDist_bound _ _)

def fibreWeight (s : SimpleFunc Site Sample) (y : Sample) : Site → ℝ :=
  (s ⁻¹' {y}).indicator (fun _ => 1)

theorem fibre_int (s : SimpleFunc Site Sample) (y : Sample) : Integrable (fibreWeight s y) β :=
  (integrable_const _).indicator (s.measurableSet_fiber y)

theorem fibre_sum (s : SimpleFunc Site Sample) (hk : Measurable k) :
    (∫ z, boundedDist (k z) (s z) ∂β) =
      ∑ y ∈ s.range, ∫ z, fibreWeight s y z * toSample y (k z) ∂β := by
  classical
  erw [← integral_finsetSum s.range (fun y _ => (fibre_int (β := β) s y).mul_bdd
    ((toSample y).continuous.measurable.comp hk).aestronglyMeasurable
    (ae_of_all _ fun z => (toSample y).norm_coe_le_norm (k z)))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply]
  rw [Finset.sum_eq_single_of_mem (s z) (s.mem_range_self z)]
  · simp only [fibreWeight,indicator_of_mem (show z ∈ s ⁻¹' {s z} from rfl),one_mul]
    rfl
  · intro y _ h
    rw [fibreWeight,indicator_of_notMem (show z ∉ s ⁻¹' {y} from Ne.symm h),zero_mul]

theorem simple_distance (s : SimpleFunc Site Sample) :
    Tendsto (fun n => ∫ z, boundedDist (L.observation n z) (s z) ∂base D P μ) atTop
      (𝓝 (∫ z, boundedDist (L.point hi z) (s z) ∂base D P μ)) := by
  rw [fibre_sum s (L.point_meas hi)]
  refine (tendsto_finsetSum s.range (fun y _ =>
    L.point_test hi (toSample y) (fibre_int s y))).congr fun n => ?_
  exact (fibre_sum s (F (L.σ n)).sample_meas).symm

end Young

end FirstMoment

end
end LSV.Calibration.CIR
