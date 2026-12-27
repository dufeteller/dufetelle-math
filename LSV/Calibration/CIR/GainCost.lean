/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainEnvelope
import LSV.Calibration.CIR.DynamicBoundary
import LSV.Calibration.CIR.ConditionalFirst

/-!
# Uniform integral of the normalized cost at a fixed factor scale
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
open Gain (order dual eta beta)
variable (n : ℕ) {j : ℕ}


def gainConstant (P : Parameters) := SmoothCut.C P.ν^2+2/P.ν^2

theorem gainConstant_pos (P : Parameters) : 0 < gainConstant P := by
  have := P.positive
  unfold gainConstant
  positivity

def lowerCharge (z : ℝ × ℝ) := gainConstant P*(1+U.I z)

def normalized (z : ℝ × ℝ) := 1+2*U.M z+4*(U.lowerCharge z/U.N)+U.X z/U.N+
    2*(U.nearZero n z/radius n^P.ν)

theorem boundary_gain (hm : P.ν ≤ m) :
    Budget U.law (fun z => U.nearZero n z/radius n^P.ν)
      (mass D.T m + D.T*ballConstant P D.T m*3^P.ν) := by
  have hr := radius_pos n
  have ht := D.pos
  have hk := ball_pos P ht m
  have hm' : 0 < mass D.T m := by unfold mass; positivity
  apply Budget.divide (hl := rpow_pos_of_pos hr P.ν)
  by_cases hn : n = 0
  · have hh := U.one_budget.dominate (U.nearZero_meas n).aestronglyMeasurable (by
      filter_upwards [U.paid_values] with z hz
      rw [abs_of_nonneg (U.nearZero_bounds n hz).1]
      exact (U.nearZero_bounds n hz).2)
    refine ⟨hh.1,(le_abs_self _).trans (hh.2.trans ?_)⟩
    rw [hn,show radius 0 = 1 by simp [radius],one_rpow,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  have hh := (U.window_budget hm (by positivity : 0 < 3*radius n)).dominate
    (U.nearZero_meas n).aestronglyMeasurable (by
      filter_upwards [U.paid_values] with z hz
      rw [abs_of_nonneg (U.nearZero_bounds n hz).1]
      have hs : SmoothCut.window n ⊆ Iio (3*radius n) := by
        simp only [SmoothCut.window,hn,ite_false]
        exact Iic_subset_Iio.mpr (by linarith)
      apply integral_mono (hz.fibre.density.indicator (SmoothCut.window_meas n))
        (hz.fibre.density.indicator measurableSet_Iio)
      intro y
      by_cases h : y ∈ SmoothCut.window n
      · rw [indicator_of_mem h,indicator_of_mem (hs h)]
      rw [indicator_of_notMem h]
      exact indicator_nonneg (fun _ _ => hz.fibre.nonnegative _) _)
  refine ⟨hh.1,(le_abs_self _).trans (hh.2.trans ?_)⟩
  rw [mul_rpow (by norm_num) hr.le,← mul_assoc,add_mul]
  exact le_add_of_nonneg_left (by positivity)

def commonCost (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (T : ℝ) (m : ℕ) :=
  mass T m + 2*(T^m*(T*WeakSolution.firstBudget P μ)) + 4*(gainConstant P*(mass T m+1)) +
    1+2*(mass T m + T*ballConstant P T m*3^P.ν)

theorem normalized_budget (hm : P.ν ≤ m) (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    Budget U.law (U.normalized n) (commonCost P μ D.T m) := by
  have hn := one_pos.trans_le U.one_le
  have h₀ : Budget U.law (fun z => U.lowerCharge z/U.N) (gainConstant P*(mass D.T m+1)) := by
    have hh := (U.one_budget.add U.energy_budget.2).scale (gainConstant_pos P).le
    apply Budget.divide (hl := hn)
    refine ⟨hh.integrable,hh.upper.trans ?_⟩
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (le_mul_of_one_le_right (by have := D.pos; unfold mass; positivity)
        U.one_le) _) (gainConstant_pos P).le
  have h₁ : Budget U.law (fun z => U.X z/U.N) 1 :=
    Budget.divide (by rw [one_mul]; exact U.energy_budget.1) hn
  exact (((U.one_budget.add ((U.conditional_first hi).scale (by norm_num : (0:ℝ) ≤ 2))).add
    (h₀.scale (by norm_num : (0:ℝ) ≤ 4))).add h₁).add
      ((U.boundary_gain n hm).scale (by norm_num : (0:ℝ) ≤ 2))
end Quadratic.Construction
end
end LSV.Calibration.CIR
