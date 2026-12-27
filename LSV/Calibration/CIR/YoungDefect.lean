/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungBarycentre

/-!
# Bounded continuous probes for loss of first moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Rigidity (State Admissible)

namespace Sample


variable (a : Sample)
abbrev absMoment := ∫ y, |y| ∂(a.law : Measure ℝ)

theorem truncate_pointwise (y : ℝ) :
    Tendsto (fun n : ℕ => boundedSize n (Nat.cast_nonneg _) y) atTop (𝓝 |y|) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |y|)] with n hn
  exact (min_eq_left hn).symm

theorem finite : Integrable (fun y => |y|) (a.law : Measure ℝ) ∧ a.absMoment ≤ a.mean :=
  LSV.nonnegative_fatou_bound (fun n => boundedSize n (Nat.cast_nonneg _))
    (fun y => |y|) a.mean (fun n => (boundedSize n (Nat.cast_nonneg _)).integrable _)
    (by fun_prop) (fun n => ae_of_all _ fun y => le_min (abs_nonneg y) (Nat.cast_nonneg _))
    (ae_of_all _ abs_nonneg) (fun n => a.bound n (Nat.cast_nonneg _))
    (ae_of_all _ truncate_pointwise)

theorem truncated_limit :
    Tendsto (fun n : ℕ => truncated n (Nat.cast_nonneg _) a.law) atTop (𝓝 a.absMoment) := by
  refine tendsto_integral_of_dominated_convergence (fun y => |y|)
    (fun n => (boundedSize n (Nat.cast_nonneg _)).continuous.aestronglyMeasurable)
    a.finite.1 (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ truncate_pointwise)
  change ‖min |y| (n:ℝ)‖ ≤ |y|
  rw [Real.norm_of_nonneg (le_min (abs_nonneg y) (Nat.cast_nonneg _))]
  exact min_le_left ..

def defect (r : ℝ) (hr : 0 ≤ r) : BoundedContinuousFunction Sample ℝ :=
  .mkOfBound ⟨fun a => min (a.mean - truncated r hr a.law) 1,
    (mean_continuous.sub ((truncated_continuous r hr).comp law_continuous)).min
      continuous_const⟩ 1 (by
        have h (z : Sample) : min (z.mean - truncated r hr z.law) 1 ∈ Icc (0:ℝ) 1 :=
          ⟨le_min (sub_nonneg.mpr (z.bound r hr)) zero_le_one,min_le_right ..⟩
        intro x y
        rw [Real.dist_eq,abs_le]
        dsimp only [ContinuousMap.coe_mk]
        constructor <;> linarith [(h x).1,(h x).2,(h y).1,(h y).2])

def loss := min (a.mean - a.absMoment) 1

theorem defect_limit :
    Tendsto (fun n : ℕ => defect n (Nat.cast_nonneg _) a) atTop (𝓝 a.loss) :=
  (tendsto_const_nhds.sub a.truncated_limit).min tendsto_const_nhds

theorem loss_nonnegative : 0 ≤ a.loss := le_min (sub_nonneg.mpr a.finite.2) zero_le_one

theorem loss_zero (h : a.loss = 0) : a.mean = a.absMoment := by
  unfold loss at h
  rcases min_choice (a.mean - a.absMoment) 1 with h' | h' <;> linarith

end Sample

end FirstMoment

end
end LSV.Calibration.CIR
