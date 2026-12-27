/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Recovery

/-!
# Derivative and energy of the size-biased square root in both regimes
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

variable (t : Ioi (0:ℝ)) (v : ι → ℝ)

theorem bias_eq (w : Inputs ι) : A.bias w = -A.current w.1 w.2.1 w.2.2 := by
  cases h : A.U.mode
  · rw [A.current_eq _ _ h,neg_neg]
    exact ((A.horizontal w.1 w.2.1).center_d w.2.2 h).symm
  · rw [A.current_plain _ _ h,A.bias_plain w h]

theorem H_continuous (y : ℝ) : Continuous (fun x => (A.horizontal t v).H x y) := by
  have he (x : ℝ) : (A.horizontal t v).H x y =
      (A.dx v (x,y) - A.slopeX (t,v,x))/(t.val*A.U.mode.w y) + -A.current t v x := by
    rw [Curve.H_eq]
    exact congrArg ((A.horizontal t v).slope x y + ·) (A.bias_eq (t,v,x))
  simp_rw [he]
  exact ((((A.dx v).property.1.continuous.comp (continuous_id.prodMk continuous_const)).sub
    (A.continuous_slopeX.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)))).div_const _).add
      (A.current_smooth t v).continuous.neg

def rootSlope (z : ℝ × ℝ) :=
  (A.horizontal t v).root z.1 z.2*(A.horizontal t v).H z.1 z.2/2

theorem rootSlope_continuous {y : ℝ} (hy : 0 < y) :
    Continuous (fun x => A.rootSlope t v (x,y)) := by
  have hr : Continuous (fun x => (A.horizontal t v).root x y) :=
    continuous_iff_continuousAt.mpr fun x => ((A.horizontal t v).root_diff x hy).continuousAt
  exact (hr.mul (A.H_continuous t v y)).div_const _

theorem xScore_measurable : Measurable (fun z : Inputs ι × ℝ => A.xScore z.1 z.2) := by
  simp_rw [xScore,Curve.H_eq]
  exact A.slopeAt_measurable.add (A.bias_measurable.comp measurable_fst)

theorem rootSlope_measurable : Measurable (A.rootSlope t v) := by
  have hz : Measurable (fun z : ℝ × ℝ => ((t,v,z.1),z.2)) := by fun_prop
  have hm : Measurable (fun z : ℝ × ℝ => A.M (t,v,z.1)) :=
    A.M_continuous.measurable.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_fst))
  have h := ((((measurable_snd.mul (A.u_measurable.comp hz)).div hm).sqrt).mul
    (A.xScore_measurable.comp hz)).div_const 2
  simp only [Function.comp_def] at h
  exact h

def gradientCost (z : ℝ × ℝ) := 4*A.U.mode.w z.2*A.rootSlope t v z^2

theorem gradientCost_measurable : Measurable (A.gradientCost t v) :=
  (measurable_const.mul (A.U.mode.measurable.comp measurable_snd)).mul
    ((A.rootSlope_measurable t v).pow_const 2)

theorem gradientCost_nonneg (x : ℝ) {y : ℝ} (hy : 0 < y) :
    0 ≤ A.gradientCost t v (x,y) :=
  mul_nonneg (mul_nonneg (by norm_num) (A.U.mode.bounds hy).1.le) (sq_nonneg _)

theorem gradient_integral (x : ℝ) :
    Integrable (fun y => A.gradientCost t v (x,y)) ray ∧
    (∫ y, A.gradientCost t v (x,y) ∂ray) = A.X (t,v,x) := by
  let C := A.horizontal t v
  let S := C.S x
  have he : (fun y => A.gradientCost t v (x,y)) =ᵐ[ray]
      (fun y => S.u y*y*S.mode.w y*C.H x y^2/S.M) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 4*S.mode.w y*(S.h y*C.H x y/2)^2 = _
    rw [div_pow,mul_pow,S.h_square hy,Slice.tilted]
    ring
  refine ⟨((C.square_integrable x).div_const _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div]
  unfold X avg
  simp only [← mul_assoc]
  rfl

end Stage

end
end LSV.Calibration.CIR
