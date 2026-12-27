/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReciprocalGradient

/-!
# Uniform costs for differentiation and dominated convergence in Corollary 2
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
variable (n : ℕ)


def premium (z : ℝ × ℝ) := (1+U.J z^2)*((1+U.M z)*(1+U.reverse z))

theorem premium_meas : Measurable U.premium :=
  (measurable_const.add (U.J_meas.pow_const 2)).mul
    ((measurable_const.add U.M_meas).mul (measurable_const.add U.reverse_meas))

theorem inverse_comparison (hz : U.h.Fibre z) (hi : U.Reverse z) :
    (U.M z)⁻¹ ≤ U.reverse z := by
  have hp : 0 < U.M z := Physical.mean_pos _ _
  have hh := (integral_product_bound hz.moment hi hz.density.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu : 0 < y := hy
    have ht := hz.nonnegative y
    exact ⟨by positivity,by positivity,le_of_eq (by field_simp)⟩)).2
  rw [hz.mass,one_pow,hz.average] at hh
  exact (inv_le_iff_one_le_mul₀ hp).mpr (by rw [mul_comm];exact hh)

theorem premium_low (hz : U.h.Fibre z) :
    U.M z*U.reverse z ≤ U.premium z ∧ U.J z^2 ≤ U.premium z ∧
    U.J z^2*(U.M z*U.reverse z) ≤ U.premium z ∧
    (1+U.M z)*(1+U.reverse z) ≤ U.premium z := by
  have hp : 0 < U.M z := Physical.mean_pos _ _
  have hd := U.reverse_pos hz
  have he : 1 ≤ (1+U.M z)*(1+U.reverse z) := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right hp.le) (le_add_of_nonneg_right hd)
  have hl := le_add_of_nonneg_left (a := U.J z^2) zero_le_one
  have hh : U.M z*U.reverse z ≤ (1+U.M z)*(1+U.reverse z) := by gcongr <;> linarith
  have hu : (1+U.M z)*(1+U.reverse z) ≤ U.premium z :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  exact ⟨hh.trans hu,hl.trans (le_mul_of_one_le_right (by positivity) he),
    mul_le_mul hl hh (by positivity) (by positivity),hu⟩

theorem log_cost (hz : U.h.Fibre z) (hi : U.Reverse z) :
    log (U.R n z)^2 ≤ 4*U.premium z := by
  have hp : 0 < U.M z := Physical.mean_pos _ _
  have hd := U.reverse_pos hz
  obtain ⟨hb,hu⟩ := U.invWeight_range n hz
  have hl := (inv_le_iff_one_le_mul₀ hb).mpr (by
    rw [mul_comm]
    exact U.reciprocal_lower n hz hi)
  refine (log_square hb).trans (mul_le_mul_of_nonneg_left
    ((add_le_add (hu.trans (U.inverse_comparison hz hi)) hl).trans
      (le_trans ?_ (U.premium_low hz).2.2.2)) (by norm_num))
  nlinarith only [mul_le_mul_of_nonneg_left (radius_le n) (mul_nonneg hp.le hd)]

theorem logSlope_cost (hr : ∀ᵐ z ∂U.law, U.Reverse z) :
    ∀ᵐ z ∂U.law, 0 ≤ U.premium z ∧ U.logSlope n z^2 ≤ U.premium z*U.X z ∧
      (U.J z*U.logSlope n z)^2 ≤ U.premium z*U.X z := by
  filter_upwards [U.estimate_eighty_three n hr,U.ae_fibres] with z h hz
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hh := h.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hx)
  obtain ⟨h₁,h₂,h₃,_⟩ := U.premium_low hz
  refine ⟨(sq_nonneg _).trans h₂,hh.trans (mul_le_mul_of_nonneg_right h₁ hx),?_⟩
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right h₃ hx)
end Quadratic.Construction
end
end LSV.Calibration.CIR
