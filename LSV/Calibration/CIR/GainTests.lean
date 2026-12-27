/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainSections
import LSV.Calibration.CIR.GainLoss

/-!
# Pointwise forms of the value and derivative estimates against a common density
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


open Gain (rate rate_pos)

theorem estimate_forty_seven (hm : 2 < (m:ℝ)) (hz : U.Values z) :
    |U.logBase n z + log (U.M z)| ≤
      (Gain.rate P.ν n * radius n^eta P.ν m*√U.N)*(U.normalized n z)^dual m := by
  rw [U.logBase_eq n hz]
  exact (U.point_bounds n hz).1.value hm

theorem estimate_forty_eight (hm : 2 < (m:ℝ)) : ∀ᵐ z ∂U.law,
    |U.gradBase n z| ≤ (√(SmoothCut.C P.ν) * radius n^(-beta P.ν m)*U.N^dual m)*
      (U.normalized n z)^dual m := by
  filter_upwards [U.paid_values,U.gradBase_square n] with z hz h
  have hn := one_pos.trans_le U.one_le
  obtain ⟨hb,hx⟩ := U.point_bounds n hz
  have ha := one_pos.trans_le hb.cost
  have hd := inv_pos.mpr (U.base_pos n hz)
  have he : (U.base n z)⁻¹ ≤ U.N*U.normalized n z := by
    rw [base,U.biased_eq n hz.fibre]
    exact hb.floor
  have hr := radius_pos n
  have hc := SmoothCut.pos P.ν
  have hh := Gain.derivative_gain hm hr (mul_pos hn ha) hd he (U.floor_cap n hz)
  rw [← sqrt_sq_eq_abs]
  refine (sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx hd.le) hr.le) hc.le))).trans ?_
  rw [Real.sqrt_mul hc.le]
  refine (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)).trans_eq ?_
  rw [mul_rpow hn.le ha.le]
  ring

theorem fixed_square (hz : U.Values z) :
    |U.logBase n z + log (U.M z)| ≤ Gain.rate P.ν n * √(radius n) *
      (√(U.lowerCharge z)+√(U.M z)) := by
  have hb := (U.point_bounds n hz).1
  have hr := radius_pos n
  have hm := hb.positive
  have hu := hb.window
  have hi := pos_of_mul_pos_left (one_pos.trans_le hb.inverse) hm.le
  have ho : 1 ≤ order P.ν := le_max_left ..
  rw [U.logBase_eq n hz,mul_add,mul_assoc,mul_assoc]
  refine hb.basic.trans (add_le_add ?_ ?_)
  · rw [← Real.sqrt_mul hr.le]
    exact mul_le_mul (by unfold Gain.rate; linarith)
      (sqrt_le_sqrt (mul_le_of_le_one_right (mul_pos hr hi).le hu.2))
      (sqrt_nonneg _) (Gain.rate_pos _ _).le
  have hg := Gain.log_growth (mul_pos (rpow_pos_of_pos hr (order P.ν)) hm).le
    (show (1/2:ℝ) ∈ Icc (1/2:ℝ) 1 by constructor <;> norm_num)
  rw [← sqrt_eq_rpow,Real.sqrt_mul (by positivity)] at hg
  have ht := rpow_le_rpow_of_exponent_ge hr (radius_le n) ho
  rw [rpow_one] at ht
  exact hg.trans (mul_le_mul (Gain.rate_le _ _) (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt ht) (sqrt_nonneg _)) (by positivity) (Gain.rate_pos _ _).le)

def action (n : ℕ) := ∫ z, U.β z * U.logBase n z ∂U.law

theorem action_limit (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    Tendsto U.action atTop (𝓝 (-U.signed)) := by
  have hβ := U.F.paid_score U.score
  have hh : MemLp (fun z => √(U.M z)) 2 U.law := by
    refine (memLp_two_iff_integrable_sq U.M_meas.sqrt.aestronglyMeasurable).mpr ?_
    exact (U.conditional_first hi).integrable.congr (ae_of_all _ fun z =>
      (sq_sqrt (show 0 ≤ U.M z from (Physical.mean_pos _ _).le)).symm)
  have hg : Integrable U.lowerCharge U.law :=
    (U.one_budget.integrable.fun_add U.energy_budget.2.integrable).const_mul _
  have hk : MemLp (fun z => √(U.lowerCharge z)) 2 U.law := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)).mpr ?_
    refine hg.congr ?_
    filter_upwards [U.paid_values] with z hz
    exact (sq_sqrt (pos_of_mul_pos_left (one_pos.trans_le (U.lowerCharge_bound hz))
      (show 0 ≤ U.M z from (Physical.mean_pos _ _).le)).le).symm
  have ht := hβ.norm.integrable_mul (hk.add hh)
  let f (z : ℝ × ℝ) := |U.β z| * (√(U.lowerCharge z)+√(U.M z))
  have hf : Integrable f U.law := ht
  have hl : Tendsto (fun n => Gain.rate P.ν n * √(radius n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (Gain.summable_rate P.ν (by norm_num : (0:ℝ) < 1/2)).tendsto_atTop_zero
  have hlim := hl.mul_const (∫ z, f z ∂U.law)
  rw [zero_mul] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
  change ‖(∫ z, U.β z * U.logBase j z ∂U.law)- -U.signed‖ ≤ _
  have hj : Integrable (fun z => U.β z * U.logBase j z) U.law :=
    hβ.integrable_mul (U.logBase_L2 j)
  have hk' : Integrable (fun z => U.β z * log (U.M z)) U.law := U.integrable
  change ‖(∫ z, U.β z * U.logBase j z ∂U.law)- -(∫ z, U.β z * log (U.M z) ∂U.law)‖ ≤ _
  rw [sub_neg_eq_add,← integral_add hj hk',
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.const_mul _) ?_
  filter_upwards [U.paid_values] with z hz
  rw [Real.norm_eq_abs,← mul_add,abs_mul]
  exact (mul_le_mul_of_nonneg_left (U.fixed_square j hz) (abs_nonneg _)).trans_eq
    (by unfold f; ring)
end Quadratic.Construction
end
end LSV.Calibration.CIR
