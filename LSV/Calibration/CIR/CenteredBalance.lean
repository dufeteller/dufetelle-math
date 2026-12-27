/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CenteredBounds

/-!
# Projected balance in Lebesgue space-time coordinates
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


def gap (n : ℕ) (u f : ℝ → ℝ) (t : ℝ) :=
  (F (L.σ n)).trace u f t - L.trace u f t

theorem gap_limit (hu : Regular u) (hf : Regular f) (ht : t ∈ Icc 0 D.T) :
    Tendsto (fun n => L.gap n u f t) atTop (𝓝 0) := by
  simpa only [sub_self] using! (L.trace_limit hu hf ht).sub_const (L.trace u f t)

theorem gap_balance (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (hu : Regular u)
    (hf : Regular f) (ht : t ∈ Icc 0 D.T) (n : ℕ) :
    L.gap n u f t - L.gap n u f 0 =
      ∫ z in past t, Compensation.row (weight F (L.centered (R (reaction P f))) n)
        (weight F (L.drift f) n) (weight F (L.diffusion f) n) u z ∂Fisher.plane D.T := by
  have he := L.difference hi hu hf ht n
  have hm : MeasurableSet (Step.slab t) := measurable_fst measurableSet_Ioc
  have hp : MeasurableSet (past t) := measurable_fst measurableSet_Iic
  rw [← integral_indicator hm,((F 0).transfer _).2,Sequence.base_plane] at he
  refine he.trans ?_
  rw [← integral_indicator hp]
  refine integral_congr_ae ?_
  filter_upwards [in_plane] with z hz
  by_cases h : z.1 ≤ t
  · rw [indicator_of_mem (show z ∈ Step.slab t from ⟨hz.1,h⟩),
      indicator_of_mem (show z ∈ past t from h),
      Projection.column_eq D P u f z _ ((F _).admissible z)]
    simp only [Compensation.row,weight,price,drift,diffusion,centered,projected,
      Projection.wu,Projection.wv,Projection.wb]
    ring
  · rw [indicator_of_notMem (show z ∉ Step.slab t from fun hz => h hz.2),
      indicator_of_notMem (show z ∉ past t from h),mul_zero]

theorem gap_integrable (hu : Regular u) (hf : Regular f) (n : ℕ) :
    Integrable (L.gap n u f) (times D.T) := by
  let k := ofCompactSupport u hu.1.continuous hu.2
  let l := ofCompactSupport f hf.1.continuous hf.2
  have h := ProbabilityMeasure.continuous_integral_boundedContinuousFunction (product k l)
  have hc : ContinuousOn (L.gap n u f) (Icc 0 D.T) :=
    (h.comp_continuousOn (F (L.σ n)).h.continuous).sub (h.comp L.continuous).continuousOn
  exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self

end Young

end FirstMoment

end
end LSV.Calibration.CIR
