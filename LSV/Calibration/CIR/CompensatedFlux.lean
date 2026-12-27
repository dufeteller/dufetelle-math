/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Cutoff

/-!
# Integration by parts for the compensated mass error
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

theorem split_ray {G : ℝ → ℝ} (hi : Integrable G ray)
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ y in Ioc a c, G y) = (∫ y in Ioc a b, G y) + ∫ y in Ioc b c, G y := by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (IntegrableOn.mono_set hi (show Ioc a b ⊆ Ioi 0 from fun _ h => ha.trans h.1))
    (IntegrableOn.mono_set hi (show Ioc b c ⊆ Ioi 0 from fun _ h => (ha.trans_le hab).trans h.1)),
    Ioc_union_Ioc_eq_Ioc hab hbc]

namespace Profile
variable {ν r : ℝ} (P : Profile ν)

def retained (r : ℝ) := ∫ y, chi ν r y * P.u y ∂ray
def error (r : ℝ) := 1 - P.retained r

theorem retained_integrable (r : ℝ) : Integrable (fun y => chi ν r y * P.u y) ray := by
  have hm : Measurable (chi ν r) := (chi_measurable ν).comp (measurable_const.prodMk measurable_id)
  refine (P.density.const_mul (1+bonus ν)).mono' (hm.aestronglyMeasurable.mul
    (show Integrable P.u ray from P.density).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (chi_bounds P.positive _ _).1 (P.u_nonneg hy))]
  exact mul_le_mul_of_nonneg_right (chi_bounds P.positive _ _).2 (P.u_nonneg hy)

theorem weighted_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => taper ν r y * P.work y) ray := by
  refine P.cauchy.1.abs.mono' ((taper_measurable ν r).aestronglyMeasurable.mul
    P.cauchy.1.aestronglyMeasurable) ?_
  filter_upwards with y
  have ht := taper_bounds P.positive hr y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

def integrand (r y : ℝ) := ν*(P.u y - chi ν r y * P.u y) + taper ν r y*P.work y

theorem integrand_integrable (hr : 0 < r) : Integrable (P.integrand r) ray :=
  (((show Integrable P.u ray from P.density).sub (P.retained_integrable r)).const_mul ν).add
    (P.weighted_integrable hr)

theorem primitive (hr : 0 < r) {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) r) (hb : 2*r < b) :
    (∫ y in Ioc a b, P.integrand r y) = -P.flux a := by
  have h₁ : (∫ y in Ioc a r, P.integrand r y) = P.flux r - P.flux a := by
    rw [← increment ha.1 ha.2.le (P.flux_ac ha.1 hr) P.flux_derivative]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    simp [integrand,chi,taper,hy.2]
  have h₂ : (∫ y in Ioc r (2*r), P.integrand r y) = P.bridge r (2*r) - P.bridge r r := by
    rw [← increment hr (by linarith : r ≤ 2*r) (P.bridge_ac hr) (P.bridge_derivative r)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    simp only [integrand,chi,taper,not_le.mpr hy.1,ite_false,hy.2,ite_true,middle,work]
    have hp : 0 < y := hr.trans hy.1
    have hh : 0 < y^ν := by positivity
    field_simp
    ring
  have h₃ : (∫ y in Ioc (2*r) b, P.integrand r y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    simp [integrand,chi,taper,not_le.mpr hy.1,not_le.mpr (by linarith [hy.1] : r < y)]
  rw [split_ray (P.integrand_integrable hr) ha.1 ha.2.le (by linarith : r ≤ b),
    split_ray (P.integrand_integrable hr) hr (by linarith : r ≤ 2*r) hb.le,
    h₁,h₂,h₃,P.bridge_left hr,P.bridge_right]
  ring

theorem identity (hr : 0 < r) :
    ν * P.error r = -(∫ y, taper ν r y * P.work y ∂ray) := by
  have hh : (∫ y, P.integrand r y ∂ray) = 0 := by
    apply integral_zero (u := P.u) P.density (P.integrand_integrable hr)
    refine ⟨r,hr,fun a ha b hb _ => ?_⟩
    rw [P.primitive hr ha hb,abs_neg,P.flux_eq ha.1]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hi : Integrable P.u ray := P.density
  have h₁ : Integrable (fun y => P.u y - chi ν r y * P.u y) ray :=
    hi.sub (P.retained_integrable r)
  unfold integrand at hh
  rw [integral_add (h₁.const_mul ν) (P.weighted_integrable hr),integral_const_mul,
    integral_sub hi (P.retained_integrable r),show (∫ y, P.u y ∂ray) = 1 from P.mass] at hh
  exact eq_neg_of_add_eq_zero_left hh

end Profile

end
end LSV.Calibration.CIR
