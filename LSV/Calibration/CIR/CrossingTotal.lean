/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingLimit

/-!
# Summable error of the infinite cutoff in the time-score pairing (65)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)


theorem retained_zero : U.retainedPair R n 0 = U.correctionAction n := by
  apply integral_congr_ae
  filter_upwards [U.paid_values] with z hz
  exact congrArg (U.β z * ·) (U.logStep_value n hz)

theorem dropped_eq :
    U.droppedTerm R n i = U.retainedPair R n i - U.retainedPair R n (i+1) := by
  have hb := U.F.paid_score U.score
  simp only [droppedTerm,discarded,Truncated.Test.sub,mul_sub,retainedPair]
  exact integral_sub (hb.integrable_mul (U.kept_L2 R n i)) (hb.integrable_mul (U.kept_L2 R n (i+1)))

def dropCost (R : Orders P.ν b) (B H : ℝ) :=
  dropFee R B H * (∑' i, crossWeight R i)^2

theorem crossing_error (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    |U.correctionAction n - U.retainedAction R n| ≤
      dropFee R B H*U.N^((1+R.exponent)/2)*(∑' i, crossWeight R i)*crossWeight R n := by
  let c := dropFee R B H*U.N^((1+R.exponent)/2)*crossWeight R n
  have hf (l : ℕ) : |U.correctionAction n-U.retainedPair R n l| ≤
      c * ∑ i ∈ Finset.range l, crossWeight R i := by
    induction l with
    | zero => simp [U.retained_zero]
    | succ l ih =>
      have hd : |U.droppedTerm R n l| ≤ c*crossWeight R l := U.dropped_bound R n l h ht
      rw [U.dropped_eq] at hd
      rw [Finset.sum_range_succ,mul_add]
      exact (abs_sub_le _ (U.retainedPair R n l) _).trans (add_le_add ih hd)
  have he := le_of_tendsto_of_tendsto'
    ((U.retained_limit R n).const_sub (U.correctionAction n)).abs
    ((crossWeight_sum R).hasSum.tendsto_sum_nat.const_mul c) hf
  exact he.trans_eq (by unfold c; ring)

/-- Absolute convergence and a uniform sublinear estimate for the discarded part. -/
theorem estimate_sixty_five (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    Summable (fun n => |U.correctionAction n-U.retainedAction R n|) ∧
    ∑' n, |U.correctionAction n-U.retainedAction R n| ≤
      dropCost R B H*U.N^((1+R.exponent)/2) := by
  have hs := (crossWeight_sum R).mul_left
    (dropFee R B H*U.N^((1+R.exponent)/2)*(∑' i, crossWeight R i))
  have he := fun n => U.crossing_error R n h ht
  have ha := Summable.of_nonneg_of_le (fun n => abs_nonneg _) he hs
  refine ⟨ha,(ha.tsum_le_tsum he hs).trans_eq ?_⟩
  rw [tsum_mul_left]
  unfold dropCost
  ring
end Quadratic.Construction
end
end LSV.Calibration.CIR
