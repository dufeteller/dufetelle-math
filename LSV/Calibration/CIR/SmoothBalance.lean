/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmoothBounds

/-!
# Compensation at the attainable boundary for smooth multipliers
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace SmoothCut
variable {ν r y x : ℝ}

variable (Q : Profile ν)


theorem product_zero {f g : ℝ → ℝ} {K : ℝ} (hf : ∀ y > 0, |f y| ≤ K)
    (hc : ∀ a > 0, ∀ b > 0, AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ y ∂ray, HasDerivAt (fun x => f x*Q.flux x) (g y) y)
    (hg : Integrable g ray) : (∫ y, g y ∂ray) = 0 := by
  apply integral_zero (u := fun y => K*Q.u y) (Q.density.const_mul K) hg
  refine ⟨1,one_pos,fun a ha b hb hab => ?_⟩
  have hp : 0 < b := ha.1.trans hab
  rw [increment ha.1 hab.le ((hc a ha.1 b hp).fun_mul (Q.flux_ac ha.1 hp)) hd,add_comm]
  apply (abs_sub _ _).trans
  have hh (y : ℝ) (hy : 0 < y) : |f y*Q.flux y| ≤ |y*(K*Q.u y)| := by
    rw [Q.flux_eq hy,abs_mul,show y*(K*Q.u y) = K*(y*Q.u y) by ring,abs_mul K]
    exact mul_le_mul_of_nonneg_right ((hf y hy).trans (le_abs_self _)) (abs_nonneg _)
  exact add_le_add (hh b hp) (hh a ha.1)

def taper (r y : ℝ) := τ (y/r)
def mass (r : ℝ) := ∫ y, cut ν r y * Q.u y ∂ray
def motion (r : ℝ) := ∫ y, taper r y * Q.work y ∂ray

theorem taper_bounds (hr : 0 < r) (hy : 0 < y) : |taper r y| ≤ 1 := by
  have hh := τ_bounds (div_pos hy hr).le
  exact (abs_of_nonneg hh.1).trans_le hh.2

theorem taper_smooth (r : ℝ) : ContDiff ℝ ∞ (taper r) := smooth_τ.comp (contDiff_id.div_const r)

theorem mass_int (hr : 0 < r) : Integrable (fun y => cut ν r y*Q.u y) ray := by
  refine (Q.density.const_mul (C ν)).mono'
    ((smooth_cut ν r).continuous.measurable.aestronglyMeasurable.mul
      (show Integrable Q.u ray from Q.density).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hh := (cut_bounds Q.positive hr hy).1
  rw [Real.norm_of_nonneg (mul_nonneg hh.1 (Q.u_nonneg hy))]
  exact mul_le_mul_of_nonneg_right hh.2 (Q.u_nonneg hy)

theorem motion_int (hr : 0 < r) : Integrable (fun y => taper r y*Q.work y) ray := by
  refine Q.cauchy.1.abs.mono' ((taper_smooth r).continuous.measurable.aestronglyMeasurable.mul
    Q.cauchy.1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (taper_bounds hr hy)

theorem identity (hr : 0 < r) : ν*(1-mass Q r) = -motion Q r := by
  have hi : Integrable Q.u ray := Q.density
  have hj : Integrable (fun y => ν*(Q.u y-cut ν r y*Q.u y)) ray := (hi.sub (mass_int Q hr)).const_mul ν
  have hk := motion_int Q hr
  have hh := product_zero Q (fun _ hy => taper_bounds hr hy)
    (fun _ _ _ _ => (show ContDiff ℝ 1 (taper r) from (taper_smooth r).of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval)
    (g := fun y => ν*(Q.u y-cut ν r y*Q.u y)+taper r y*Q.work y) (by
      filter_upwards [Q.flux_derivative,ae_restrict_mem measurableSet_Ioi] with y hd hy
      have ht := ((smooth_τ.differentiable (by simp) (y/r)).hasDerivAt.comp y
        ((hasDerivAt_id' y).div_const r))
      have hn := Q.positive
      convert ht.mul hd using 1
      · rfl
      rw [Q.flux_eq hy]
      dsimp only [cut,shape,taper,Function.comp_apply]
      field_simp
      ring) (hj.fun_add hk)
  rw [integral_add hj hk,integral_const_mul,integral_sub hi (mass_int Q hr),
    show (∫ y, Q.u y ∂ray) = 1 from Q.mass] at hh
  exact eq_neg_of_add_eq_zero_left hh

end SmoothCut
end
end LSV.Calibration.CIR
