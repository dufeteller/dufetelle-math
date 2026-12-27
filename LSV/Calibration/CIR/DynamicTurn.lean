/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicCentered

/-!
# The two estimates for the price derivative of the biased cutoff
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


theorem turn_cauchy (hz : U.h.Fibre z) (hi : Integrable (fun y => U.charge (z,y)) ray)
    {f : ℝ → ℝ} (hf : Integrable f ray)
    (h : ∀ y > 0, (θ P.ν n y-1)^2 * U.root (z,y)^2 ≤ f y) :
    U.turn n z ^ 2 ≤ (∫ y, f y ∂ray)*U.X z := by
  obtain ⟨hc,he⟩ := U.centered_integral n hz hi
  rw [← he]
  refine (integral_product_bound hf hi hc.aestronglyMeasurable ?_).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hh := h y hy
  have hp : 0 ≤ U.charge (z,y) := by rw [U.charge_eq];positivity
  refine ⟨(by positivity : 0 ≤ (θ P.ν n y-1)^2 * U.root (z,y)^2).trans hh,hp,?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh hp)
  rw [U.charge_eq,centered]
  ring

theorem turn_estimates (hz : U.h.Fibre z) (hi : Integrable (fun y => U.charge (z,y)) ray) :
    U.turn n z ^ 2 ≤ C P.ν^2 * U.biasedNear n z * U.X z ∧
    U.turn n z ^ 2 ≤ 6*C P.ν^2 * radius n * U.biased n z * U.X z := by
  constructor
  · rw [biasedNear,← integral_const_mul]
    refine U.turn_cauchy n hz hi ((hz.biased.1.indicator (SmoothCut.window_meas n)).const_mul _) ?_
    intro y hy
    by_cases h : y ∈ window n
    · rw [indicator_of_mem h]
      have ht := pow_le_pow_left₀ (abs_nonneg _) (SmoothCut.deviation n P.positive hy) 2
      rw [sq_abs] at ht
      exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    rw [indicator_of_notMem h,SmoothCut.outside _ _ h,sub_self]
    simp
  rw [biased,S,← integral_const_mul]
  refine U.turn_cauchy n hz hi ((U.density_row (multiplier P n) hz).1.const_mul _) ?_
  intro y hy
  rw [density,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (SmoothCut.deviation_square n P.positive hy) (sq_nonneg _)

theorem turn_bounds : ∀ᵐ z ∂U.law,
    |U.turn n z| ≤ C P.ν * √(U.biasedNear n z) * √(U.X z) ∧
    |U.turn n z| ≤ 3*C P.ν * √(radius n*U.biased n z*U.X z) := by
  filter_upwards [U.paid_values,U.F.paid_ac.ae_le (U.F.prices_ac.ae_le
    (U.charge_rows .price))] with z hz hi
  obtain ⟨h₁,h₂⟩ := U.turn_estimates n hz.fibre hi
  have hc := SmoothCut.pos P.ν
  have hv := (U.biasedNear_bounds n hz.fibre).1
  have hs := U.biased_pos n hz
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hr := radius_pos n
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,sq_sqrt hv,sq_sqrt hx]
    exact h₁
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (by positivity)]
  have he : 0 ≤ C P.ν^2 * radius n * U.biased n z * U.X z := by positivity
  nlinarith only [h₂,he]

end Quadratic.Construction
end
end LSV.Calibration.CIR
