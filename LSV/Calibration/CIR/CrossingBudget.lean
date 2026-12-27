/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingRegion

/-!
# The gain from the contrast of masses on the active region in (64)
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


open Truncated (surplus)

def charge64 (R : Orders P.ν b) (B H : ℝ) :=
  14*R.crossCost*(|H|+|B|+1)

theorem charge64_pos : 0 < charge64 R B H := by
  have := one_pos.trans_le R.crossCost_one
  unfold charge64
  positivity

theorem estimate_sixty_four (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    Budget U.law ((U.crossingSet R n i).indicator (fun z => U.service i z/radius i))
      (charge64 R B H*radius i^surplus b R.α R.k*U.N^R.exponent) := by
  have hn := one_pos.trans_le U.one_le
  have hc := one_pos.trans_le R.crossCost_one
  have hr := radius_pos i
  have he := (U.holderScale_budget R h ht).scale
    (show 0 ≤ 14*R.crossCost*radius i^surplus b R.α R.k*U.N^R.exponent by positivity)
  have hb : 1 < b := by linarith [R.high]
  obtain ⟨hi,hb'⟩ := he.dominate (((U.service_meas i).div_const
    (radius i)).indicator (U.crossing_meas R n i)).aestronglyMeasurable (by
    filter_upwards [U.paid_values,U.two_bounds hb h] with z hz hs
    have hl := (U.layer_bounds i hz).1.1
    have hm : 0 < U.M z := Physical.mean_pos _ _
    have hx : 0 ≤ U.I z := U.energy.row_positive _ _
    obtain ⟨ha,hz',hj,hI⟩ := U.holderScale_bounds R hs.1
    have hp := one_pos.trans_le ha
    by_cases hw : z ∈ U.crossingSet R n i
    · obtain ⟨h₁,h₂,_⟩ := U.crossing_bounds R n i hz hw
      obtain ⟨h₃,h₄⟩ := R.local_cost hx U.one_le hr ha h₂ hI
      have hh := Truncated.normalized hb R.k_pos hl (U.layer_bounds n hz).1.1
        (one_pos.trans_le hs.1) hm.le (radius_le n) (rpow_pos_of_pos hr R.α)
        (rpow_le_one hr.le (radius_le i) R.α_pos.le) h₁ (hs.2 n).2 ha (by positivity)
        h₃ ((hs.2 i).1.trans h₄) hz' hj
      rw [indicator_of_mem hw,service,abs_of_nonneg (by positivity)]
      exact (div_le_div_of_nonneg_right hh hr.le).trans (R.cross_scale U.one_le hr ha h₃)
    rw [indicator_of_notMem hw,abs_zero]
    positivity)
  refine ⟨hi,(le_abs_self _).trans (hb'.trans_eq ?_)⟩
  unfold charge64
  ring

theorem crossing_integral (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    (∫ z in U.crossingSet R n i, U.J z^2*(U.M z/U.layer i z)/radius i ∂U.law) ≤
      charge64 R B H*radius i^surplus b R.α R.k*U.N^R.exponent := by
  have hh := U.estimate_sixty_four R n i h ht
  rw [← integral_indicator (U.crossing_meas R n i)]
  refine (le_abs_self _).trans ((hh.dominate ((((U.J_meas.pow_const 2).mul
    (U.M_meas.div (U.layer_meas _))).div_const _).indicator
      (U.crossing_meas R n i)).aestronglyMeasurable ?_).2)
  filter_upwards [U.paid_values] with z hz
  by_cases hw : z ∈ U.crossingSet R n i
  · have hl := (U.layer_bounds i hz).1.1
    have hm : 0 < U.M z := Physical.mean_pos _ _
    have hr := radius_pos i
    simp only [indicator_of_mem hw,Pi.mul_apply,Pi.div_apply]
    rw [abs_of_nonneg (by positivity),service,← mul_div_assoc]
    gcongr; linarith
  simp [hw]
end Quadratic.Construction
end
end LSV.Calibration.CIR
