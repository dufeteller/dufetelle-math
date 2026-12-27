/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicSourceScale

/-!
# The weighted source estimate (10.13) after localization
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


def localizedSource (z : ℝ × ℝ) :=
  U.α n i z * U.reaction n z + U.γ n i z * U.reaction 0 z -
    U.curvature n i z * ((U.flow n z - U.ratio n z*U.flow 0 z)*U.dLog n z)

def sourceDelta (z : ℝ × ℝ) := U.localizedSource (n+1) i z - U.localizedSource n i z

def rateCost (P : Parameters) (u : ℝ) :=
  binCost P * (3*reactionCost P + 2*curvatureCost P u)

theorem rate_pos (P : Parameters) (u : ℝ) : 0 < rateCost P u := by
  have hh := binCost_pos P
  have hr := reactionCost_pos P
  have hc := curvatureCost_pos P u
  unfold rateCost
  positivity

theorem localizedSource_meas : Measurable (U.localizedSource n i) := by
  obtain ⟨ha,hb,hc⟩ := U.fields_meas n i
  exact ((ha.mul (U.reaction_meas n)).add (hb.mul (U.reaction_meas 0))).sub
    (hc.mul (((U.flow_meas n).sub ((U.ratio_meas n).mul (U.flow_meas 0))).mul (U.dLog_meas n)))

theorem sourceDelta_meas : Measurable (U.sourceDelta n i) :=
  (U.localizedSource_meas _ _).sub (U.localizedSource_meas _ _)

theorem localizedSource_bound (hj : j = n ∨ j = n+1) :
    ∀ᵐ z ∂U.law, |U.localizedSource j i z| ≤
      rateCost P D.H.hi*Λ n*√(U.ratio j z/radius j)*U.total z := by
  filter_upwards [U.paid_values,U.reactions j,U.chain_error j] with z hz ht he
  obtain ⟨ha,hb,hc⟩ := U.coefficient_size n i hj hz
  have hk := binCost_pos P
  have hl := zero_lt_one.trans_le (Λ_one n)
  rw [localizedSource]
  refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  have h₁ := mul_le_mul ha ht.1 (abs_nonneg _) (by positivity)
  have h₂ : |U.γ j i z| * |U.reaction 0 z| ≤ binCost P*Λ n *
      (reactionCost P * √(U.ratio j z/radius j)*U.total z) := by
    refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ?_
    rw [mul_comm (U.ratio j z),mul_assoc]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have h₃ := mul_le_mul hc he (abs_nonneg _) (by positivity)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by unfold rateCost;ring)

theorem localizedSource_scale (hj : j = n ∨ j = n+1) :
    ∀ᵐ z ∂U.law, |U.localizedSource j i z| ≤
      rateCost P D.H.hi*Λ n*(2*√((radius i)⁻¹/radius n))*U.total z := by
  filter_upwards [U.paid_values,U.localizedSource_bound n i hj] with z hz ht
  have hk := rate_pos P D.H.hi
  have hl := zero_lt_one.trans_le (Λ_one n)
  have hu := zero_lt_one.trans_le (U.total_bounds hz).1
  by_cases h : U.band j i z
  · exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (U.band_scale n i hj h) (by positivity)) hu.le)
  obtain ⟨ha,hb,hc⟩ := U.off j i hz h
  simp only [localizedSource,ha,hb,hc,zero_mul,add_zero,sub_zero,abs_zero]
  positivity

theorem estimate_thirteen (ht : Budget U.law U.total (K*U.N)) :
    Budget U.law (fun z => |U.sourceDelta n i z|)
      ((4*rateCost P D.H.hi*K)*Λ n*√((radius i)⁻¹/radius n)*U.N) := by
  have hk := rate_pos P D.H.hi
  have hl := zero_lt_one.trans_le (Λ_one n)
  obtain ⟨hi,hb⟩ := (ht.scale (by positivity :
    0 ≤ 4*rateCost P D.H.hi*Λ n*√((radius i)⁻¹/radius n))).dominate
    (U.sourceDelta_meas n i).norm.aestronglyMeasurable (by
      filter_upwards [U.localizedSource_scale n i (.inr rfl),U.localizedSource_scale n i (.inl rfl)]
        with z ha he
      rw [Real.norm_eq_abs,abs_abs,sourceDelta]
      exact (abs_sub ..).trans ((add_le_add ha he).trans_eq (by ring)))
  exact ⟨hi,((le_abs_self _).trans hb).trans_eq (by ring)⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
