/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungMean

/-!
# Strong convergence of conditional means with no higher moment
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


theorem compare (hr : 0 ≤ r) (n : ℕ) :
    (∫ z, L.meanDiff hi n z ∂base D P μ) ≤
      (∫ z, L.limited hi r n z ∂base D P μ) +
        ∫ z, largePart r ((F (L.σ n)).M z) ∂base D P μ := by
  have ha := ((integrable_const r).fun_add (L.M_int hi)).mono'
    (L.limited_meas hi r n).aestronglyMeasurable (ae_of_all _ (L.limited_bound hi hr n))
  have hb : Integrable (fun z => largePart r ((F (L.σ n)).M z)) (base D P μ) :=
    (F (L.σ n)).mean_int.indicator ((F _).M_meas measurableSet_Ioi)
  rw [← integral_add ha hb]
  refine integral_mono (L.diff_int hi n) (ha.add hb) fun z => ?_
  have hp := (F (L.σ n)).M_pos z
  have hq := L.M_pos hi z
  have he : L.meanDiff hi n z ≤ (F (L.σ n)).M z + L.M hi z := by
    rw [meanDiff,abs_le]
    constructor <;> linarith
  by_cases h : r < (F (L.σ n)).M z
  · simp only [largePart,indicator_of_mem (show (F (L.σ n)).M z ∈ Ioi r from h),
      id_eq,limited,← min_add_add_right,le_min_iff]
    exact ⟨le_add_of_nonneg_right hp.le,by linarith⟩
  have hh : L.meanDiff hi n z ≤ r+L.M hi z := he.trans (add_le_add_left (not_lt.mp h) _)
  simp [limited,largePart,h,min_eq_left hh]

theorem strong_mean :
    Tendsto (fun n => ∫ z, |(F (L.σ n)).M z - L.M hi z| ∂base D P μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (Step.mean_tails D P L.initial_nonnegative hi (half_pos hε))).exists
  filter_upwards [(L.limited_limit hi hr).eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  exact (L.compare hi hr n).trans_lt ((add_lt_add_of_lt_of_le hn (h _ _)).trans_eq (add_halves ε))

end Young

end FirstMoment

end
end LSV.Calibration.CIR
