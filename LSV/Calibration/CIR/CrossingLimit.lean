/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingSeries

/-!
# Stabilisation of the products and convergence in the time-score pairing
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


def retained (z : ℝ × ℝ) :=
  limUnder atTop (fun i => (U.kept R n i).value z)

theorem kept_limit (hz : U.Values z) :
    Tendsto (fun i => (U.kept R n i).value z) atTop (𝓝 (U.retained R n z)) := by
  have ha := (radius_limit.rpow_const (Or.inr R.α_pos.le)).mul_const (SmoothCut.C P.ν)
  rw [zero_rpow R.α_pos.ne',zero_mul] at ha
  obtain ⟨l,hl⟩ := eventually_atTop.1
    (ha.eventually (gt_mem_nhds (mul_pos R.height_pos (U.layer_bounds n hz).1.1)))
  have he : ∀ i ≥ l, (U.kept R n i).value z = (U.kept R n l).value z := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have hw := (U.test_low R n (n+i+1) hz ((mul_le_mul_of_nonneg_left
        (U.layer_bounds _ hz).1.2 (rpow_nonneg (radius_pos _).le _)).trans_lt
        (hl (n+i+1) (by omega)))).1
      simp only [kept,Truncated.Test.mul,hw,mul_one,ih]
  have ht : Tendsto (fun i => (U.kept R n i).value z) atTop (𝓝 ((U.kept R n l).value z)) :=
    tendsto_const_nhds.congr' ((eventually_atTop.2 ⟨l,he⟩).mono fun _ h => h.symm)
  rwa [retained,ht.limUnder_eq]

theorem retained_bound (hz : U.Values z) : |U.retained R n z| ≤ stepLimit P :=
  le_of_tendsto (U.kept_limit R n hz).abs (Eventually.of_forall fun i => U.kept_le R n i hz)

def retainedPair := ∫ z, U.β z*(U.kept R n i).value z ∂U.law
def retainedAction := ∫ z, U.β z*U.retained R n z ∂U.law

theorem kept_L2 : MemLp (U.kept R n i).value 2 U.law := by
  have hm := (U.kept R n i).measurable
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ((U.one_budget.integrable.const_mul (stepLimit P^2)).mono'
      (hm.pow_const 2).aestronglyMeasurable ?_)
  filter_upwards [U.paid_values] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _),mul_one,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (U.kept_le R n i hz) 2

theorem retained_limit :
    Tendsto (fun i => U.retainedPair R n i) atTop (𝓝 (U.retainedAction R n)) := by
  have hb := U.F.paid_score U.score
  have hi := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mp hb
  refine tendsto_integral_of_dominated_convergence _
    (fun i => (hb.integrable_mul (U.kept_L2 R n i)).aestronglyMeasurable)
    (hi.fun_add (U.one_budget.integrable.const_mul (stepLimit P^2))) (fun i => ?_) ?_
  · filter_upwards [U.paid_values] with z hz
    rw [Real.norm_eq_abs,abs_mul,mul_one]
    nlinarith only [mul_le_mul_of_nonneg_left (U.kept_le R n i hz) (abs_nonneg (U.β z)),
      sq_nonneg (|U.β z|-stepLimit P),sq_abs (U.β z),sq_nonneg (U.β z),sq_nonneg (stepLimit P)]
  filter_upwards [U.paid_values] with z hz
  exact (U.kept_limit R n hz).const_mul _
end Quadratic.Construction
end
end LSV.Calibration.CIR
