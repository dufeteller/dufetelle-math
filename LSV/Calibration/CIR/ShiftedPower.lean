/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LinearSequence

/-!
# An auxiliary superlinear potential for every real order above one
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace Shifted
open Mode.Growth (const shifted)
variable (P : Parameters) {μ : ProbabilityMeasure (ℝ × ℝ)} {b y : ℝ} (hb : 1 < b)


def potential : Potential := Potential.plain (fun y => (1+y)^b) (by fun_prop)
  ((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr
    (zero_le_one.trans hb.le))).continuousOn (fun y hy => by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
        (show 1 ≤ 1+y by linarith) hb.le)

theorem initial (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^b) (μ : Measure (ℝ × ℝ))) :
    (potential hb).Initial μ := by
  refine ⟨hy,(((integrable_const (1:ℝ)).fun_add hi).const_mul (2^b)).mono'
    ((potential hb).measurable.comp measurable_snd).aestronglyMeasurable ?_⟩
  filter_upwards [hy] with z hz
  change ‖(1+z.2)^b‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_add_rpow_le _ _ hz (zero_le_one.trans hb.le)

theorem superlinear :
    Tendsto (fun z => (potential hb).U z/z) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (sub_pos.mpr hb))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [rpow_sub_one hy.ne']
  exact div_le_div_of_nonneg_right (rpow_le_rpow hy.le
    (show y ≤ 1+y by linarith) (zero_le_one.trans hb.le)) hy.le

def slope (b y : ℝ) := b*(1+y)^(b-1)
def curve (b y : ℝ) := b*(b-1)*(1+y)^(b-1-1)

theorem curve_growth (b : ℝ) : Mode.plain.Growth (curve b) := by
  refine (const (b*(b-1))).mul ?_
  rcases le_total 0 (b-1-1) with h|h
  · exact shifted h
  refine Mode.Growth.bounded (K := 1) (by fun_prop) (fun y hy => ?_)
  rw [abs_of_nonneg (by positivity)]
  exact rpow_le_one_of_one_le_of_nonpos (by linarith) h

include hb in
theorem polynomial_drift : Mode.plain.Growth
    (fun y => P.generator y (slope b y) (curve b y)) :=
  (((const P.κ).mul ((const P.θ).sub Mode.Growth.id)).mul
    ((const b).mul (shifted (sub_nonneg.mpr hb.le)))).add
    ((((const (P.σ^2)).mul Mode.Growth.id).div_const 2).mul (curve_growth b))

def barrier : Barrier P (potential hb) where
  slope := slope b
  curvature := curve b
  first y hy := by
    simpa only [Function.comp_def,mul_one] using!
      (hasDerivAt_rpow_const (x := 1+y) (p := b) (Or.inl (by positivity))).comp y
        ((hasDerivAt_id' y).const_add (1:ℝ))
  second y hy := by
    simpa only [Function.comp_def,mul_one,← mul_assoc] using!
      (((hasDerivAt_rpow_const (x := 1+y) (p := b-1) (Or.inl (by positivity))).comp y
        ((hasDerivAt_id' y).const_add (1:ℝ))).const_mul b)
  measurable := (polynomial_drift P hb).measurable
  growth := by
    obtain ⟨n,C,hC,h⟩ := (polynomial_drift P hb).bound
    refine ⟨0,↑(n+1),C*2^((n+1:ℕ):ℝ),P.positive,by positivity,fun y hy => ?_⟩
    refine (h y hy).trans ?_
    have he : Mode.plain.radius y = 1+y := by
      simp only [Mode.radius,Mode.w,inv_one,max_eq_left (show 1 ≤ 1+y by linarith)]
    rw [he,mul_assoc,Weighted.R,neg_zero,rpow_zero]
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine le_trans (pow_le_pow_right₀ (by linarith : 1 ≤ 1+y) (Nat.le_succ n)) ?_
    rw [← rpow_natCast]
    exact (one_add_rpow_le _ _ hy.le (by positivity)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

theorem polynomial : (barrier P hb).Polynomial where
  value := shifted (zero_le_one.trans hb.le)
  first := (const _).mul (shifted (sub_nonneg.mpr hb.le))
  second := curve_growth b

theorem upper :
    ∃ C : ℝ, ∀ y > 0, (barrier P hb).drift y ≤ C := by
  let B := b*P.κ*P.θ+P.σ^2/2*b*(b-1)
  have hk := P.hk
  have ht := P.ht
  have hp := sub_pos.mpr hb
  have hp' : 0 < b := zero_lt_one.trans hb
  have hB : 0 < B := by unfold B;positivity
  refine ⟨B*(1+B/(b*P.κ))^(b-1),fun y hy => ?_⟩
  have he : y*(1+y)^(b-1-1) ≤ (1+y)^(b-1) := by
    rw [rpow_sub_one (by positivity : 1+y ≠ 0),← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [rpow_pos_of_pos (by positivity : 0 < 1+y) (b-1)]
  have hu : (barrier P hb).drift y ≤ (B-b*P.κ*y)*(1+y)^(b-1) := by
    change P.generator y (slope b y) (curve b y) ≤ _
    unfold Parameters.generator Parameters.drift slope curve B
    linarith only [mul_le_mul_of_nonneg_left he
      (show 0 ≤ P.σ^2/2*b*(b-1) by positivity)]
  refine hu.trans ?_
  rcases le_total y (B/(b*P.κ)) with h|h
  · exact mul_le_mul (sub_le_self _ (by positivity))
      (rpow_le_rpow (by positivity) (by linarith) hp.le) (by positivity) hB.le
  rw [div_le_iff₀ (by positivity)] at h
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith : B-b*P.κ*y ≤ 0)
    (by positivity)).trans (by positivity)

end Shifted
end
end LSV.Calibration.CIR
