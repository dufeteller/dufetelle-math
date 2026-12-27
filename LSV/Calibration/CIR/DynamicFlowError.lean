/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicFlow

/-!
# Localizing the normalized flux about the price current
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


def fee (P : Parameters) (u : ℝ) := coefficient P u * (C P.ν + C P.ν + 2*C P.ν/P.ν)

theorem fee_pos (P : Parameters) (u : ℝ) : 0 < fee P u := by
  have hc := zero_lt_one.trans_le (coefficient_one P u)
  have hn := P.positive
  have hp := SmoothCut.pos P.ν
  unfold fee
  positivity

theorem scale_bounds (z : ℝ × ℝ) :
    1 ≤ U.scale z ∧ |U.J z| ≤ U.scale z ∧ √(U.X z) ≤ U.scale z ∧ √(U.I z) ≤ U.scale z := by
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hi : 0 ≤ U.I z := U.energy.row_positive _ _
  have hs : 0 ≤ U.scale z := sqrt_nonneg _
  have hh := U.scale_square z
  exact ⟨le_of_sq_le_sq (by nlinarith [sq_nonneg (U.J z)]) hs,
    le_of_sq_le_sq (by rw [sq_abs,hh];linarith) hs,
    (sqrt_le_iff).mpr ⟨hs,by linarith [sq_nonneg (U.J z)]⟩,
    (sqrt_le_iff).mpr ⟨hs,by linarith [sq_nonneg (U.J z)]⟩⟩

theorem small_tails (hz : U.Values z) :
    U.nearZero n z ≤ U.ω n z ∧ U.biasedNear n z ≤ U.ω n z ∧ √(U.biasedNear n z) ≤ U.ω n z := by
  obtain ⟨hh,h₁,h₂⟩ := U.ω_bounds n hz
  have he : U.ω n z ^ 2 ≤ U.ω n z := by nlinarith [hh.1,hh.2]
  exact ⟨h₁.trans he,h₂.trans he,(sqrt_le_iff).mpr ⟨hh.1,h₂⟩⟩

theorem flow_error : ∀ᵐ z ∂U.law,
    |U.flow n z - U.J z/2| ≤ fee P D.H.hi * U.ω n z * U.scale z := by
  filter_upwards [U.turn_bounds n,U.paid_values,U.F.paid_ac.ae_le U.F.price_dates]
    with z ht hz hs
  have hc := SmoothCut.pos P.ν
  have hp := P.positive
  have hw := (U.ω_bounds n hz).1.1
  obtain ⟨h₀,h₁,h₂,h₃⟩ := U.scale_bounds z
  have hu := zero_lt_one.trans_le h₀
  obtain ⟨he,hf,hg⟩ := U.small_tails n hz
  have ha := U.flow_bound n (a := 1) hs
  rw [mul_one] at ha
  have hv := (U.Z_error n hz.fibre).trans (mul_le_mul_of_nonneg_left hf hc.le)
  have hb := (U.cross_bounds n hz.fibre).2.1.trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  have hi := (U.inverse_mean hz).trans (div_le_div_of_nonneg_right h₃ hp.le)
  refine ha.trans ?_
  rw [div_eq_mul_inv (|U.mix n z|)]
  calc
    _ ≤ coefficient P D.H.hi * (U.scale z * (C P.ν*U.ω n z) +
        C P.ν*U.ω n z*U.scale z + 2*C P.ν*U.ω n z*(U.scale z/P.ν)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul h₁ hv (abs_nonneg _) hu.le) (ht.1.trans ?_))
        (mul_le_mul hb hi (by positivity) (by positivity))) (zero_le_one.trans (coefficient_one ..))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hg hc.le) h₂ (sqrt_nonneg _) (by positivity)
    _ = _ := by unfold fee; ring

theorem flow_scale : ∀ᵐ z ∂U.law, |U.flow n z| ≤ (1+fee P D.H.hi)*U.scale z := by
  filter_upwards [U.flow_error n,U.paid_values] with z h hz
  have hh := U.scale_bounds z
  have hp := fee_pos P D.H.hi
  rw [add_mul,one_mul,add_comm]
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hp.le (U.ω_bounds n hz).1.2) (zero_le_one.trans hh.1)
  have hb : |U.J z/2| ≤ U.scale z := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans hh.2.1
  linarith [abs_sub_abs_le_abs_sub (U.flow n z) (U.J z/2)]

end Quadratic.Construction
end
end LSV.Calibration.CIR
