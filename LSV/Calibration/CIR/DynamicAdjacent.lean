/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicFlowError
import LSV.Calibration.CIR.ChainLog

/-!
# Adjacent ratio estimates on the support of a logarithmic bin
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
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

variable (i : ℕ) {j : ℕ}


def stepCost (P : Parameters) := 36*C P.ν
def logCost (P : Parameters) := 18*C P.ν * stepCost P
def binCost (P : Parameters) := 3*Bin.K*size P

theorem step_one (P : Parameters) : 1 ≤ stepCost P := by unfold stepCost; linarith [SmoothCut.one_le P.ν]
theorem logCost_pos (P : Parameters) : 0 < logCost P := by
  have hc := SmoothCut.pos P.ν
  unfold logCost stepCost
  positivity
theorem binCost_pos (P : Parameters) : 0 < binCost P := by
  have hc := zero_lt_one.trans_le (size_one P)
  have hk := zero_lt_one.trans_le Bin.K_one
  unfold binCost
  positivity

theorem adjacent (hz : U.Values z) :
    U.ratio (n+1) z ≤ 18*C P.ν * U.ratio n z ∧ U.ratio n z ≤ 18*C P.ν * U.ratio (n+1) z := by
  obtain ⟨Q,_,_,he,_⟩ := hz.profile
  have hh := SmoothCut.L_comparable Q n
  rw [he,he] at hh
  have hl := (U.ℒ_bounds hz.fibre).1.le
  unfold ratio
  rw [← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hh.1 hl,div_le_div_of_nonneg_right hh.2 hl⟩

theorem region_upper (hz : U.Values z) (he : U.region n i z) :
    U.ratio n z ≤ stepCost P*(radius i)⁻¹ ∧ U.ratio (n+1) z ≤ stepCost P*(radius i)⁻¹ := by
  have hh := U.adjacent n hz
  have hc := SmoothCut.one_le P.ν
  have hk := SmoothCut.pos P.ν
  have hb := inv_pos.mpr (radius_pos i)
  have hx : 2*(radius i)⁻¹ ≤ stepCost P * (radius i)⁻¹ :=
    mul_le_mul_of_nonneg_right (by unfold stepCost; linarith) hb.le
  have ht {x : ℝ} (h : x ≤ 2*(radius i)⁻¹) : 18*C P.ν * x ≤ stepCost P * (radius i)⁻¹ :=
    (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by unfold stepCost;ring)
  exact he.elim (fun h => ⟨h.2.trans hx,hh.1.trans (ht h.2)⟩)
    (fun h => ⟨hh.2.trans (ht h.2),h.2.trans hx⟩)

theorem movements : ∀ᵐ z ∂U.law,
    |U.ratio (n+1) z-U.ratio n z| ≤ stepCost P * U.ω n z * U.ratio n z ∧
    |log (U.ratio (n+1) z)-log (U.ratio n z)| ≤ logCost P * U.ω n z := by
  filter_upwards [U.estimate_four n,U.paid_values] with z h hz
  have hc := SmoothCut.pos P.ν
  have hl := (U.layer_bounds n hz).1.1
  have ht := (U.ℒ_bounds hz.fibre).1
  have hu := h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (U.small_tails n hz).1 (by positivity)) hl.le)
  constructor
  · rw [ratio,ratio,← sub_div,abs_div,abs_of_pos ht,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu ht.le
  apply le_of_mul_le_mul_left _ hl
  exact (U.ratio_motion n hz).trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq
    (by unfold logCost stepCost;ring))

theorem ω_decreases (hz : U.h.Fibre z) : U.ω (n+1) z ≤ U.ω n z := by
  have hh {f : ℝ → ℝ} (hi : Integrable f ray) (hp : ∀ y, 0 ≤ f y) :
      (∫ y, (window (n+1)).indicator f y ∂ray) ≤ ∫ y, (window n).indicator f y ∂ray := by
    refine integral_mono (hi.indicator (SmoothCut.window_meas _))
      (hi.indicator (SmoothCut.window_meas _)) (fun y => ?_)
    by_cases h : y ∈ window (n+1)
    · rw [indicator_of_mem h,indicator_of_mem (SmoothCut.window_sub n h)]
    rw [indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => hp _) _
  exact sqrt_le_sqrt (max_le_max (hh hz.density hz.nonnegative) (hh hz.biased.1 fun _ => sq_nonneg _))

end Quadratic.Construction
end
end LSV.Calibration.CIR
