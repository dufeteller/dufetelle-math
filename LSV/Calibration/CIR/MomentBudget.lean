/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MomentQuotient
import LSV.Calibration.CIR.MomentSupply
import LSV.Calibration.CIR.UniformCost
import LSV.Calibration.CIR.DynamicSeparation

/-!
# The common cost of the projected masses in (58)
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


def holderScale (R : Orders P.ν b) (z : ℝ × ℝ) :=
  U.supplied b z+U.toll R.k z+U.I z/U.N

def expense58 (ν b B H : ℝ) :=
  14*(1+Truncated.cost ν)^(1/b)*(|H|+|B|+1)

theorem expense58_pos (P : Parameters) (b B H : ℝ) : 0 < expense58 P.ν b B H := by
  have := Truncated.cost_pos P.positive
  unfold expense58
  positivity

theorem holderScale_budget (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    Budget U.law (U.holderScale R) (|H|+|B|+1) := by
  have hi : Budget U.law (fun z => U.I z/U.N) 1 :=
    Budget.divide (by rw [one_mul]; exact U.energy_budget.2) (one_pos.trans_le U.one_le)
  have hh := (h.bound.add ht).add hi
  exact ⟨hh.integrable,hh.upper.trans
    (add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) le_rfl)⟩

theorem holderScale_bounds (hs : 1 ≤ U.supplied b z) :
    1 ≤ U.holderScale R z ∧ U.supplied b z ≤ U.holderScale R z ∧
    |U.J z|^(R.k:ℝ) ≤ U.holderScale R z ∧
    1+U.I z ≤ U.N*U.holderScale R z := by
  have hi : 0 ≤ U.I z := U.energy.row_positive _ _
  have hn := U.one_le
  have hp := one_pos.trans_le hn
  have ht := (U.toll_bounds R.k z).1
  have hj : |U.J z|^(R.k:ℝ) ≤ U.toll R.k z := by
    rw [rpow_natCast,toll]
    exact le_add_of_nonneg_left (by positivity)
  have hh := div_nonneg hi hp.le
  unfold holderScale
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  exact ⟨by linarith,by linarith,by linarith,by
    nlinarith only [hn,mul_le_mul_of_nonneg_left (show 1 ≤ U.supplied b z+U.toll R.k z
      by linarith) hp.le]⟩

def service (n : ℕ) (z : ℝ × ℝ) := (1+U.J z^2)*U.M z/U.layer n z

theorem service_meas : Measurable (U.service n) :=
  ((measurable_const.add (U.J_meas.pow_const 2)).mul U.M_meas).div (U.layer_meas _)

theorem service_zero : U.service 0 = U.burden := rfl

theorem estimate_fifty_eight (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    Budget U.law (U.service n) (expense58 P.ν b B H*U.N^(1/b)) := by
  have hn := one_pos.trans_le U.one_le
  have hc := Truncated.cost_pos P.positive
  have he := (U.holderScale_budget R h ht).scale
    (show 0 ≤ 14*((1+Truncated.cost P.ν)*U.N)^(1/b) by positivity)
  obtain ⟨hi,hb⟩ := he.dominate (U.service_meas n).aestronglyMeasurable (by
    filter_upwards [U.paid_values,U.two_bounds (by linarith [R.high]) h] with z hz hs
    have hl := (U.layer_bounds n hz).1.1
    have hm : 0 < U.M z := Physical.mean_pos _ _
    have hx : 0 ≤ U.I z := U.energy.row_positive _ _
    obtain ⟨ha,hz',hj,hI⟩ := U.holderScale_bounds R hs.1
    have hp := one_pos.trans_le ha
    obtain ⟨ho,hu⟩ := hs.2 n
    have hh := ho.trans (mul_le_mul_of_nonneg_left
      ((add_le_add_right (mul_le_of_le_one_left hx (radius_le n)) 1).trans hI) hc.le)
    have h₀ : 1 ≤ (1+Truncated.cost P.ν)*U.N*U.holderScale R z := by
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right hc.le) U.one_le) ha
    have h₁ := Truncated.normalized (by linarith [R.high] : 1 < b) R.k_pos hl hl
      (one_pos.trans_le hs.1) hm.le (radius_le n) one_pos le_rfl (by rw [one_mul])
      hu ha (by positivity) h₀ (hh.trans (by rw [mul_assoc]; gcongr; linarith)) hz' hj
    rw [one_rpow,mul_one] at h₁
    rw [service,abs_of_nonneg (by positivity)]
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (show (U.holderScale R z)^Truncated.levy b R.k ≤ U.holderScale R z from by
        simpa [Truncated.levy] using rpow_le_rpow_of_exponent_le ha R.room.le) (by positivity)))
  refine ⟨hi,(le_abs_self _).trans (hb.trans_eq ?_)⟩
  rw [expense58,mul_rpow (by positivity) hn.le]
  ring
end Quadratic.Construction
end
end LSV.Calibration.CIR
