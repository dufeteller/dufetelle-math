/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainCost
import LSV.Calibration.CIR.DynamicGradient

/-!
# Verification of the pointwise bounds on conditional fibres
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


theorem lowerCharge_bound (hz : U.Values z) : 1 ≤ U.lowerCharge z*U.M z := by
  obtain ⟨Q,hM,hI,_,_⟩ := hz.profile
  have hh := Q.inverse_mean_bound
  rw [hM,hI] at hh
  have hi : 0 ≤ U.I z := U.energy.row_positive _ _
  have hm : 0 < U.M z := Physical.mean_pos _ _
  have hn := P.positive
  have ha : 1 ≤ 2/P.ν^2 * (U.M z*U.I z) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith
  unfold lowerCharge gainConstant
  nlinarith only [ha,mul_nonneg (sq_nonneg (SmoothCut.C P.ν)) (mul_nonneg hi hm.le),
    mul_nonneg (sq_nonneg (SmoothCut.C P.ν)) hm.le,
    mul_nonneg (by positivity : 0 ≤ 2/P.ν^2) hm.le]

theorem point_bounds (hz : U.Values z) :
    Gain.Bounds P.ν (radius n) (U.layer n z) (U.M z) (U.lowerCharge z)
      (U.nearZero n z) U.N (U.normalized n z) ∧ U.X z ≤ U.N*U.normalized n z := by
  have hn := one_pos.trans_le U.one_le
  have hr := radius_pos n
  have hp := rpow_pos_of_pos hr P.ν
  have hw := U.nearZero_bounds n hz
  have hm : 0 < U.M z := Physical.mean_pos _ _
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hb : 0 < U.lowerCharge z :=
    pos_of_mul_pos_left (one_pos.trans_le (U.lowerCharge_bound hz)) hm.le
  have h₁ := (div_pos hb hn).le
  have h₂ := div_nonneg hx hn.le
  have h₃ := div_nonneg hw.1 hp.le
  obtain ⟨Q,_,hI,hL,hU⟩ := hz.profile
  have hc := (SmoothCut.L_close Q n).2
  have he := SmoothCut.L_control Q n
  rw [hU,hL] at hc
  rw [sq_abs,hU,hL,hI] at he
  refine ⟨⟨hr,radius_le n,hm,(U.layer_bounds n hz).1.1.le,by linarith only [hc],hw,U.one_le,?_,?_,?_,?_,
    ?_,U.lowerCharge_bound hz⟩,?_⟩
  · unfold normalized; linarith
  · unfold normalized; linarith
  · rw [mul_comm U.N,← div_le_iff₀ hn,mul_div_assoc]
    unfold normalized; linarith
  · rw [mul_comm (radius n^P.ν),← div_le_iff₀ hp,mul_div_assoc]
    unfold normalized; linarith
  · exact he.trans_eq (by unfold lowerCharge gainConstant; ring)
  rw [mul_comm U.N,← div_le_iff₀ hn]
  unfold normalized; linarith

def base (z : ℝ × ℝ) := radius n^order P.ν+U.biased n z
def logBase (z : ℝ × ℝ) := log (U.base n z)
def gradBase (z : ℝ × ℝ) := U.dBiased n z / U.base n z

theorem base_pos (hz : U.Values z) : 0 < U.base n z :=
  add_pos (rpow_pos_of_pos (radius_pos n) _) (U.biased_pos n hz)

theorem logBase_meas : Measurable (U.logBase n) :=
  (measurable_const.add (U.S_meas _)).log

theorem gradBase_meas : Measurable (U.gradBase n) :=
  (U.dS_meas _).div (measurable_const.add (U.S_meas _))

theorem logBase_eq (hz : U.Values z) : U.logBase n z + log (U.M z) =
    log (U.layer n z+radius n^order P.ν*U.M z) := by
  have hm : 0 < U.M z := Physical.mean_pos _ _
  rw [logBase,← log_mul (U.base_pos n hz).ne' hm.ne',base,U.biased_eq n hz.fibre,
    add_mul,div_mul_cancel₀ _ hm.ne',add_comm]

theorem gradBase_square : ∀ᵐ z ∂U.law,
    U.gradBase n z ^ 2 ≤ SmoothCut.C P.ν * (U.X z*(U.base n z)⁻¹/radius n) := by
  filter_upwards [U.slope_bound (multiplier P n),U.paid_values] with z h hz
  have hp := U.base_pos n hz
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hr := radius_pos n
  have hc := SmoothCut.pos P.ν
  have ht : U.dBiased n z ^ 2 ≤ U.biased n z * (SmoothCut.C P.ν/radius n*U.X z) := h
  have hu : U.biased n z ≤ U.base n z := le_add_of_nonneg_left (rpow_nonneg hr.le _)
  rw [gradBase,div_pow]
  exact (div_le_div_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right hu (by positivity)))
    (sq_nonneg _)).trans_eq (by field_simp)
end Quadratic.Construction
end
end LSV.Calibration.CIR
