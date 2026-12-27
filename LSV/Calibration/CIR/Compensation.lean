/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensatedFlux

/-!
# The compensation estimate (2.3) and its use in (8.3)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Profile
variable {ν : ℝ} (P : Profile ν)

variable {r : ℝ}

def edge (r : ℝ) := ∫ y in Ioc 0 (2*r), P.cost y

theorem edge_nonneg (r : ℝ) : 0 ≤ P.edge r :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono (fun _ hy => P.cost_nonneg hy.1))

theorem compensation (hr : 0 < r) :
    |P.error r|^2 ≤ 2*r/ν^2 * P.edge r := by
  let G := (Iic (2*r)).indicator P.cost
  have hi : Integrable G ray := (show Integrable P.cost ray from P.energy).indicator measurableSet_Iic
  have he : (∫ y, G y ∂ray) = P.edge r := by
    unfold G edge ray
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi]
  have hf : Integrable P.u ray := P.density
  have hh : (∫ y, taper ν r y * P.work y ∂ray)^2 ≤ (∫ y, 2*r*P.u y ∂ray) *
      (∫ y, G y ∂ray) := by
    refine (integral_product_bound (hf.const_mul (2*r)) hi
      (P.weighted_integrable hr).aestronglyMeasurable ?_).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu := P.u_nonneg hy
    have hc := P.cost_nonneg hy
    have hp : 0 < y := hy
    refine ⟨mul_nonneg (by positivity) hu,?_⟩
    by_cases h : y ≤ 2*r
    · simp only [G,indicator_of_mem (show y ∈ Iic (2*r) from h),hc,true_and]
      rw [mul_pow,P.work_sq,P.flux_eq hp]
      have ht := taper_bounds P.positive hr y
      apply le_trans (mul_le_of_le_one_left (by positivity) (show (taper ν r y)^2 ≤ 1 by
        nlinarith [ht.1,ht.2]))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hu) hc
    simp [G,taper,h,
      show ¬ y ≤ r by linarith]
  rw [integral_const_mul,show (∫ y, P.u y ∂ray) = 1 from P.mass,mul_one,he,
    show (∫ y, taper ν r y * P.work y ∂ray) = -(ν*P.error r) from
      by linarith [P.identity hr],neg_sq,mul_pow] at hh
  rw [sq_abs,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos P.positive),mul_comm]
  exact hh

theorem mean_pos : 0 < P.M := by
  have hn : 0 ≤ P.I :=
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => P.cost_nonneg hy))
  exact pos_of_mul_pos_left ((sq_pos_of_pos P.positive).trans_le P.inverse_mean_bound) hn

theorem retained_nonneg (r : ℝ) : 0 ≤ P.retained r :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
    mul_nonneg (chi_bounds P.positive r y).1 (P.u_nonneg hy))

/-- The probability density h² of the size-biased law. -/
def tilted (y : ℝ) := y * P.u y / P.M

def approx (r : ℝ) := √(∫ y, chi ν r y / y * P.tilted y ∂ray)

theorem approx_eq (r : ℝ) : P.approx r = √(P.retained r) / √P.M := by
  unfold approx retained
  rw [← Real.sqrt_div' _ P.mean_pos.le,← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < y := hy
  unfold tilted
  have hm := P.mean_pos
  field_simp

theorem weighted_error (r : ℝ) :
    P.M * ((√P.M)⁻¹ - P.approx r)^2 ≤ |P.error r|^2 := by
  have hm := P.mean_pos
  have h := P.retained_nonneg r
  have hs := Real.sq_sqrt h
  have he : P.M * ((√P.M)⁻¹ - P.approx r)^2 = (1-√(P.retained r))^2 := by
    rw [P.approx_eq,← one_div,← sub_div,div_pow,Real.sq_sqrt hm.le]
    field_simp
  rw [he,sq_abs,error,show 1-P.retained r = (1-√(P.retained r))*(1+√(P.retained r)) by
    nlinarith only [hs],mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sqrt_nonneg (P.retained r)])

theorem compensated_approx (hr : 0 < r) :
    P.M * ((√P.M)⁻¹ - P.approx r)^2 ≤ 2*r/ν^2 * P.edge r :=
  (P.weighted_error r).trans (P.compensation hr)

end Profile

end
end LSV.Calibration.CIR
