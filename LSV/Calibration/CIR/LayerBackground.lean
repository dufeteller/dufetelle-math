/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerProbe

/-!
# Removing the smooth background from the price flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

variable {ν K B : ℝ}


def flux (a q : Field) (z : Pt) :=
  deriv (fun x => a (z.1,x)*q (z.1,x)) z.2 + a z*q z

def background : Field := fun z => grad base z + base z

theorem x_grad {z : Pt} (h : ContDiffAt ℝ ∞ f z) :
    HasDerivAt (fun x => f (z.1,x)) (grad f z) z.2 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))

theorem background_smooth {z : Pt} (ht : z.1 ∈ times) :
    ContDiffAt ℝ ∞ background z := by
  have hh := base_smooth ((by norm_num : (0:ℝ) ≤ 1/4).trans ht.1) (z := z)
  exact (((hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).add hh)

theorem background_cont : ContinuousOn background box :=
  fun _ hz => (background_smooth hz.1).continuousAt.continuousWithinAt

theorem background_grad : ContinuousOn (grad background) box :=
  fun z hz => (((background_smooth (z := z) hz.1).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).continuousAt.continuousWithinAt

theorem background_bound : ∃ B ≥ 0, ∀ z ∈ box, |grad background z| ≤ B := by
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn background_grad
  exact ⟨max B 0,le_max_right _ _,fun z hz => (Real.norm_eq_abs _).symm.le.trans
    ((hB z hz).trans (le_max_left _ _))⟩

namespace Frequency
variable (F : Frequency)

theorem background_parts (hr : Fine r) (ht : t ∈ times) :
    (∫ x in prices, background (t,x)*grad (F.probe r) (t,x)) =
    -(∫ x in prices, grad background (t,x)*F.probe r (t,x)) := by
  have hd : ContinuousOn (fun x => grad background (t,x)) prices :=
    background_grad.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)
  have he : Continuous (fun x => grad (F.probe r) (t,x)) :=
    (F.grad_cont hr.1).comp (continuous_const.prodMk continuous_id)
  have hl : (-1:ℝ) ≤ 1 := by norm_num
  have hb (x : ℝ) : HasDerivAt (fun y => background (t,y)) (grad background (t,x)) x :=
    x_grad (z := (t,x)) (background_smooth ht)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hb x) (fun x _ => F.probe_x hr.1 t x)
    (hd.intervalIntegrable_of_Icc hl) (he.intervalIntegrable _ _)
  have hu : cut (-1) = 0 := small.zero_of_le_dist (by norm_num [small,Real.dist_eq])
  have hv : cut 1 = 0 := small.zero_of_le_dist (by norm_num [small,Real.dist_eq])
  have hz (x : ℝ) (hx : cut x = 0) : F.probe r (t,x) = 0 := by simp [probe,hx]
  rw [hz _ hu,hz _ hv,mul_zero,mul_zero,sub_zero,zero_sub] at hi
  rw [prices,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hl,← intervalIntegral.integral_of_le hl]
  exact hi

end Frequency

end Wave
end
end LSV.Calibration.CIR
