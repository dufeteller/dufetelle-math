/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicGradient
import LSV.Calibration.CIR.DynamicRemoval

/-!
# Regularized inverse multipliers on the size-biased fibres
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


def reverse (z : ℝ × ℝ) := ∫ y, y⁻¹ * U.h.conditional (z,y) ∂ray

def Reverse (z : ℝ × ℝ) := Integrable (fun y => y⁻¹ * U.h.conditional (z,y)) ray

theorem reverse_meas : Measurable U.reverse :=
  (measurable_snd.inv.mul U.h.conditional_measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem reverse_pos (hz : U.h.Fibre z) : 0 ≤ U.reverse z := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hy)) (hz.nonnegative y)

def invWeight : Multiplier where
  w y := (y+radius n)⁻¹
  B := (radius n)⁻¹
  meas := by fun_prop
  pos := inv_pos.mpr (radius_pos n)
  bound y hy := ⟨(inv_pos.mpr (add_pos hy (radius_pos n))).le,
    inv_anti₀ (radius_pos n) (le_add_of_nonneg_left hy.le)⟩

abbrev R := U.S (invWeight n)

theorem inv_row (hz : U.h.Fibre z) :
    Integrable (fun y => y⁻¹ * U.root (z,y)^2) ray ∧
    (∫ y, y⁻¹ * U.root (z,y)^2 ∂ray) = (U.M z)⁻¹ := by
  have he : (fun y => y⁻¹ * U.root (z,y)^2) =ᵐ[ray]
      fun y => U.h.conditional (z,y) / U.M z := by
    filter_upwards [hz.horizontal,ae_restrict_mem measurableSet_Ioi] with y hy hy'
    have hp : 0 < y := hy'
    rw [hy,← mul_div_assoc,inv_mul_cancel_left₀ hp.ne']
  exact ⟨(hz.density.div_const _).congr he.symm,by rw [integral_congr_ae he,integral_div,hz.mass,one_div]⟩

theorem inv_square (hz : U.h.Fibre z) (hi : U.Reverse z) :
    Integrable (fun y => (y⁻¹)^2 * U.root (z,y)^2) ray ∧
    (∫ y, (y⁻¹)^2 * U.root (z,y)^2 ∂ray) = U.reverse z / U.M z := by
  have he : (fun y => (y⁻¹)^2 * U.root (z,y)^2) =ᵐ[ray]
      fun y => y⁻¹ * U.h.conditional (z,y) / U.M z := by
    filter_upwards [hz.horizontal,ae_restrict_mem measurableSet_Ioi] with y hy hy'
    have hp : 0 < y := hy'
    rw [hy,← mul_div_assoc,pow_two,mul_assoc,inv_mul_cancel_left₀ hp.ne']
  unfold Reverse at hi
  exact ⟨(hi.div_const _).congr he.symm,by rw [integral_congr_ae he,integral_div];rfl⟩

theorem invWeight_range (hz : U.h.Fibre z) : U.R n z ∈ Ioc 0 (U.M z)⁻¹ := by
  obtain ⟨hi,he⟩ := U.inv_row hz
  have hj := (U.density_row (invWeight n) hz).1
  constructor
  · apply (U.first_bounds hz).1.trans_le
    refine integral_mono_ae (U.density_row first hz).1 hj ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp : 0 < y := hy
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (add_pos hp (radius_pos n))
      (by linarith [radius_le n] : y+radius n ≤ 1+y)) (sq_nonneg _)
  refine (integral_mono_ae hj hi ?_).trans_eq he
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hy (le_add_of_nonneg_right (radius_pos n).le))
    (sq_nonneg _)
theorem reciprocal_lower (hz : U.h.Fibre z) (hi : U.Reverse z) :
    1 ≤ U.R n z * (U.M z * (1+radius n * U.reverse z)) := by
  have hp : 0 < U.M z := Physical.mean_pos _ _
  have hr := radius_pos n
  unfold Reverse at hi
  have hu := hz.density.fun_add (hi.const_mul (radius n))
  have hb := (integral_product_bound (U.density_row (invWeight n) hz).1
    (hu.const_mul (U.M z)) hz.density.aestronglyMeasurable (by
      filter_upwards [hz.horizontal,ae_restrict_mem measurableSet_Ioi] with y hy hy'
      have h : 0 < y := hy'
      have hh := hz.nonnegative y
      rw [density,hy]
      change 0 ≤ (y+radius n)⁻¹ * (y*U.h.conditional (z,y)/U.M z) ∧ _
      refine ⟨by positivity,by positivity,le_of_eq ?_⟩
      change _ = (y+radius n)⁻¹ * (y*U.h.conditional (z,y)/U.M z) * _
      field_simp)).2
  rw [hz.mass,one_pow,integral_const_mul,integral_add hz.density (hi.const_mul _),
    integral_const_mul,hz.mass] at hb
  exact hb

theorem reciprocal_limit (hz : U.h.Fibre z) :
    Tendsto (fun n => U.R n z) atTop (𝓝 (U.M z)⁻¹) := by
  obtain ⟨hi,he⟩ := U.inv_row hz
  rw [← he]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (U.density_row (invWeight n) hz).1.aestronglyMeasurable) hi (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp : 0 < y := hy
    have h := radius_pos n
    change ‖(y+radius n)⁻¹ * U.root (z,y)^2‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hp (le_add_of_nonneg_right h.le)) (sq_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h : 0 < y := hy
  have he : Tendsto (fun n => y+radius n) atTop (𝓝 y) := by
    simpa using radius_limit.const_add y
  exact (he.inv₀ h.ne').mul_const _

end Quadratic.Construction
end
end LSV.Calibration.CIR
