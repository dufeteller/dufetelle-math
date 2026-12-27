/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.EntropyBound

/-!
# Inverse moments from the plain vertical Fisher information
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (w : Inputs ι) (B : Barrier A.P A.U)

variable (hp : B.Polynomial) (hw : A.U.mode = .plain) {α : ℝ}

theorem fractional {y : ℝ} (hy : 0 < y) (hα : 0 < α) (ha : α < (1:ℝ)/2) :
    (y^(-α))^2*y^2 ≤ (1+y)*y := by
  have he : (y^(-α))^2*y = y^(1-2*α) := by
    rw [← rpow_mul_natCast hy.le,← rpow_add_one hy.ne']
    norm_num
    ring_nf
  have hb : y^(1-2*α) ≤ 1+y := by
    rcases le_total y 1 with h|h
    · exact (rpow_le_one hy.le h (by linarith)).trans (le_add_of_nonneg_right hy.le)
    exact (rpow_le_self_of_one_le h (by linarith)).trans (le_add_of_nonneg_left zero_le_one)
  rw [sq y,← mul_assoc,he]
  exact mul_le_mul_of_nonneg_right hb hy.le

def fractionalWork (α y : ℝ) := (A.slice w).u y * y^(-α) * (y*A.g w B y)

include hp hw

theorem fractional_bound (hα : 0 < α) (ha : α < (1:ℝ)/2) :
    Integrable (A.fractionalWork w B α) ray ∧
    (∫ y, A.fractionalWork w B α y ∂ray)^2 ≤ (1+A.M w)*A.I w B := by
  let S := A.slice w
  have hm := (((S.measurable_u.mul (measurable_id.pow_const (-α))).mul
    (measurable_id.mul (A.g_growth w B hp).measurable)))
  have he : A.avg w (fun y => 1+y) = 1+A.M w := by
    rw [A.avg_add w (Mode.Growth.const _) Mode.Growth.id,avg_const]
    rfl
  rw [← he]
  refine integral_product_bound (((Mode.Growth.const 1).add Mode.Growth.id).integrable w)
    ((A.fisher_growth w B hp).integrable w) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  have hu := (A.slice w).u_pos hy
  rw [fisher,hw,Mode.w,fractionalWork]
  refine ⟨by positivity,by positivity,?_⟩
  have hh := mul_le_mul_of_nonneg_left (fractional hy hα ha)
    (mul_nonneg (sq_nonneg ((A.slice w).u y)) (sq_nonneg (A.g w B y)))
  linarith only [hh]

theorem fractional_identity (hα : 0 < α) (ha : α < min A.P.ν (1/2)) :
    (A.P.ν-α)*(A.slice w).moment (-α) = -(∫ y, A.fractionalWork w B α y ∂ray) := by
  let S := A.slice w
  let u (y : ℝ) := y^(-α)*S.u y
  let F y := y*u y
  let G y := (A.P.ν-α)*u y + A.fractionalWork w B α y
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt F (G y) y := by
    have hh := (hasDerivAt_rpow_const (p := -α) (Or.inl hy.ne')).mul (A.flux_dy w B hy)
    rw [show F = (fun z => z^(-α)) * (fun z => z*S.u z) from funext fun _ => mul_left_comm ..]
    convert hh using 1
    dsimp only [G,u,S,fractionalWork]
    rw [rpow_sub_one hy.ne']
    field_simp
    ring
  have hi : Integrable u ray := S.power_integrable (show 0 < A.P.ν + -α by
    linarith [(lt_min_iff.mp ha).1])
  have hj := (A.fractional_bound w B hp hw hα (lt_min_iff.mp ha).2).1
  have hk : Integrable G ray := (hi.const_mul _).add hj
  have he : (∫ y, G y ∂ray) = 0 := by
    apply integral_zero hi hk
    refine ⟨1,one_pos,fun a ha' b _ hab => ?_⟩
    have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (IntegrableOn.mono_set hk (fun _ h => ha'.1.trans h.1))
    have hc : ContinuousOn F (Icc a b) := fun y hy =>
      (hd y (ha'.1.trans_le hy.1)).continuousAt.continuousWithinAt
    rw [← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hc
        (fun y hy => hd y (ha'.1.trans hy.1)) hh]
    exact (abs_sub _ _).trans_eq (add_comm _ _)
  unfold G at he
  rw [integral_add (hi.const_mul _) hj,integral_const_mul] at he
  exact eq_neg_of_add_eq_zero_left he

theorem fractional_moment (hα : 0 < α) (ha : α < min A.P.ν (1/2)) :
    (A.slice w).moment (-α) ≤ A.dissipationScale w B/(A.P.ν-α) := by
  rw [le_div_iff₀ (sub_pos.mpr (lt_min_iff.mp ha).1),mul_comm,A.fractional_identity w B hp hw hα ha]
  refine le_of_sq_le_sq ?_ (A.scale_nonneg w B)
  rw [neg_sq,scale_sq]
  exact (A.fractional_bound w B hp hw hα (lt_min_iff.mp ha).2).2

end Stage

end
end LSV.Calibration.CIR
