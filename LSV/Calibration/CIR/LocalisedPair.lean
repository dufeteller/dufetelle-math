/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedMass

/-!
# Recovery of the retained pairing from the increments in (66)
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


def localPair := ∫ z, U.β z*U.increment R n i z ∂U.law

theorem local_limit :
    Tendsto (fun l => ∑ i ∈ Finset.range l, U.localPair R n i) atTop
      (𝓝 (U.retainedAction R n)) := by
  let a := fun i => ∫ z, U.β z*U.moving R n i z ∂U.law
  have hb : MemLp U.β 2 U.law := U.F.paid_score U.score
  have hc : MemLp (fun _ => movingCap P) 2 U.law := by
    refine (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr ?_
    simpa only [mul_one] using U.one_budget.integrable.const_mul (movingCap P^2)
  have hi : Integrable (fun z => |U.β z| * movingCap P) U.law := hb.norm.integrable_mul hc
  have hm (i : ℕ) : AEStronglyMeasurable (fun z => U.β z*U.moving R n i z) U.law :=
    hb.aestronglyMeasurable.mul (U.moving_meas R n i).aestronglyMeasurable
  have he (i : ℕ) : ∀ᵐ z ∂U.law, ‖U.β z*U.moving R n i z‖ ≤ |U.β z| * movingCap P := by
    filter_upwards [U.paid_values] with z hz
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (U.moving_bound R n i hz) (abs_nonneg _)
  have hg (i : ℕ) := hi.mono' (hm i) (he i)
  have ht : Tendsto a atTop (𝓝 (U.retainedAction R n)) :=
    tendsto_integral_of_dominated_convergence _ hm hi he
      (U.paid_values.mono fun z hz => (U.moving_limit R n hz).const_mul _)
  have ha (i : ℕ) : U.localPair R n i = a (i+1)-a i := by
    simp only [localPair,increment,mul_sub,a,integral_sub (hg (i+1)) (hg i)]
  have hz : a 0 = 0 := by simp [a,moving]
  simpa only [ha,Finset.sum_range_sub a,hz,sub_zero] using ht
end Quadratic.Construction
end
end LSV.Calibration.CIR
