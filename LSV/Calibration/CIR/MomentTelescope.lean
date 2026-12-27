/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MomentCoarse

/-!
# Recovery of the singular term by adjacent logarithms in (60)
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
variable {b H B : ℝ} {k : ℝ≥0} (n : ℕ)

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}


def layerLog (z : ℝ × ℝ) := log (U.layer n z)
def logCorrection (z : ℝ × ℝ) := U.layerLog (n+1) z - U.layerLog n z

theorem layerLog_meas : Measurable (U.layerLog n) := (U.layer_meas _).log

theorem logCorrection_eq (hz : U.Values z) :
    U.logCorrection n z = log (U.layer (n+1) z/U.layer n z) := by
  rw [log_div (U.layer_bounds (n+1) hz).1.1.ne' (U.layer_bounds n hz).1.1.ne']
  rfl

theorem layerLog_domination : ∃ f : Field, Integrable f U.law ∧
    ∀ᵐ z ∂U.law, ∀ j, U.layerLog j z^2 ≤ f z := by
  refine ⟨_,(U.one_budget.integrable.const_mul (SmoothCut.C P.ν) |>.fun_add
    ((U.one_budget.integrable.fun_add U.energy_budget.2.integrable).const_mul
      (Truncated.cost P.ν))).const_mul 4,?_⟩
  filter_upwards [U.paid_values] with z hz
  obtain ⟨Q,_,hI,hL,_⟩ := hz.profile
  intro j
  have hh := U.layer_bounds j hz
  have hi : 0 ≤ U.I z := U.energy.row_positive _ _
  have hx := Truncated.inverse Q j
  rw [hL,hI] at hx
  rw [mul_one]
  exact (log_square hh.1.1).trans (mul_le_mul_of_nonneg_left (add_le_add hh.1.2
    (hx.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_of_le_one_left hi (radius_le j)) _) (Truncated.cost_pos P.positive).le))) (by norm_num))

theorem layerLog_L2 : MemLp (U.layerLog n) 2 U.law := by
  obtain ⟨f,hi,hh⟩ := U.layerLog_domination
  refine (memLp_two_iff_integrable_sq (U.layerLog_meas n).aestronglyMeasurable).mpr
    (hi.mono' ((U.layerLog_meas n).pow_const 2).aestronglyMeasurable ?_)
  filter_upwards [hh] with z hz
  exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hz n)

theorem layerLog_limit (hz : U.Values z) :
    Tendsto (fun j => U.layerLog j z) atTop (𝓝 0) := by
  obtain ⟨Q,_,_,he,_⟩ := hz.profile
  simpa only [log_one,layerLog] using
    ((SmoothCut.L_limit Q).congr (fun j => he j)).log one_ne_zero

theorem estimate_sixty :
    Tendsto (fun i => ∫ z, ((∑ j ∈ Finset.range i, U.logCorrection j z) -
      log (1/U.ℒ z))^2 ∂U.law) atTop (𝓝 0) := by
  obtain ⟨f,hi,hh⟩ := U.layerLog_domination
  have h : Tendsto (fun i => ∫ z, U.layerLog i z^2 ∂U.law) atTop (𝓝 0) := by
    rw [← MeasureTheory.integral_zero (ℝ × ℝ) ℝ (μ := U.law)]
    refine tendsto_integral_of_dominated_convergence _
      (fun j => ((U.layerLog_meas j).pow_const 2).aestronglyMeasurable)
      hi (fun j => ?_) ?_
    · filter_upwards [hh] with z hz
      exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hz j)
    filter_upwards [U.paid_values] with z hz
    simpa using (U.layerLog_limit hz).pow 2
  apply h.congr
  intro i
  apply integral_congr_ae
  filter_upwards with z
  simp only [logCorrection,Finset.sum_range_sub (fun j => U.layerLog j z)]
  simp only [layerLog,
    U.layer_zero,one_div,log_inv,sub_neg_eq_add,sub_add_cancel]

def correctionAction := ∫ z, U.β z*U.logCorrection n z ∂U.law

theorem correction_limit :
    Tendsto (fun i => ∑ j ∈ Finset.range i, U.correctionAction j) atTop (𝓝 U.singular) := by
  have hb := U.F.paid_score U.score
  let a := fun j => ∫ z, U.β z*U.layerLog j z ∂U.law
  have ha (j : ℕ) : Integrable (fun z => U.β z*U.layerLog j z) U.law :=
    hb.integrable_mul (U.layerLog_L2 j)
  have he (j : ℕ) : U.correctionAction j = a (j+1)-a j := by
    simp only [correctionAction,logCorrection,a,mul_sub,integral_sub (ha (j+1)) (ha j)]
  have hl : Tendsto a atTop (𝓝 0) := by
    obtain ⟨f,hi,hh⟩ := U.layerLog_domination
    have hu := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mp hb
    rw [← MeasureTheory.integral_zero (ℝ × ℝ) ℝ (μ := U.law)]
    refine tendsto_integral_of_dominated_convergence _ (fun j => (ha j).aestronglyMeasurable)
      (hu.fun_add hi) (fun j => ?_) ?_
    · filter_upwards [hh] with z hz
      rw [Real.norm_eq_abs,abs_mul]
      nlinarith only [hz j,sq_nonneg (|U.β z|-|U.layerLog j z|),sq_abs (U.β z),
        sq_abs (U.layerLog j z),sq_nonneg (U.β z),sq_nonneg (U.layerLog j z)]
    filter_upwards [U.paid_values] with z hz
    simpa using (U.layerLog_limit hz).const_mul (U.β z)
  have hs : U.singular = 0-a 0 := by
    simp only [singular,one_div,log_inv,mul_neg,integral_neg,zero_sub,a,layerLog,U.layer_zero]
  simp only [hs,he,Finset.sum_range_sub a]
  exact hl.sub_const _
end Quadratic.Construction
end
end LSV.Calibration.CIR
