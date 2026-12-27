/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeightedCurrent

/-!
# Logarithmic mean correction for the unweighted price contribution
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Curve
variable (C : Curve) (x : ℝ)

def X := (∫ y, (C.S x).u y * y * C.H x y ^ 2 ∂ray)/(C.S x).M

theorem X_nonneg : 0 ≤ C.X x := by
  apply div_nonneg _ (C.S x).M_pos.le
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_nonneg (mul_pos ((C.S x).u_pos hy) hy).le (sq_nonneg _)

theorem shift_zero (h : (C.S x).mode = .plain) : C.shift x = 0 := by
  have he := (C.weighted_center x).2
  simp only [h,Mode.w,one_mul] at he
  exact he

theorem plain_covariance (h : (C.S x).mode = .plain) :
    let S := C.S x
    Integrable (fun y => S.u y*y*C.H x y*C.f x y) ray ∧
    (∫ y, S.u y*y*C.H x y*C.f x y ∂ray) = S.M*C.X x := by
  intro S
  have he : (fun y => S.u y*y*C.H x y*C.f x y) = fun y =>
      S.u y*y*C.H x y^2 + S.u y*y*C.H x y*C.logM x := by
    funext y
    unfold H
    ring
  have hi := C.square_integrable x
  dsimp only at hi
  simp only [h,Mode.w,mul_one] at hi
  obtain ⟨hj,hj'⟩ := C.biased_center x
  rw [he]
  refine ⟨hi.add (hj.mul_const _),?_⟩
  rw [integral_add hi (hj.mul_const _),integral_mul_const,hj',zero_mul,add_zero,X,
    mul_div_cancel₀ _ S.M_pos.ne']

theorem plain_root_energy :
    C.X x = ∫ y, 4*(_root_.deriv (fun z => C.root z y) x)^2 ∂ray := by
  rw [X,← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [(C.root_diff x hy).deriv,div_pow,mul_pow,root,sq_sqrt
    (div_pos (mul_pos hy ((C.S x).u_pos hy)) (C.S x).M_pos).le]
  ring

end Curve

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (t : Ioi (0:ℝ)) (v : ι → ℝ)
  (hw : A.U.mode = .plain)

include hw in
theorem testX_plain (x : ℝ) {y : ℝ} (hy : 0 < y) :
    A.testX (t,v,x) y = (A.horizontal t v).f x y := by
  rw [A.testX_slope t v x hy,hw,Mode.w,one_mul,Curve.f,
    (A.horizontal t v).shift_zero x hw,sub_zero]

include hw in
theorem current_plain (x : ℝ) : A.current t v x = (A.horizontal t v).logM x := by
  let C := A.horizontal t v
  change C.average (A.priceProbe t v) x / (C.S x).M = C.Mx x / (C.S x).M
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change (C.S x).u y * (y*A.testX (t,v,x) y) = _
  rw [A.testX_plain t v hw x hy,← mul_assoc]

include hw in
theorem current_plain_derivative (x : ℝ) :
    deriv (A.current t v) x = A.bend t v x + (A.horizontal t v).X x := by
  let w : Inputs ι := (t,v,x)
  let C := A.horizontal t v
  let S := C.S x
  let P := A.priceProbe t v
  have he : C.centeredFlow P x =ᵐ[ray] fun y =>
      S.u y * (y*A.testXX w y) + S.u y*y*C.H x y*C.f x y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change S.u y * (C.H x y * (y*A.testX (t,v,x) y) + y*A.testXX w y) = _
    rw [A.testX_plain t v hw x hy]
    change S.u y * (C.H x y * (y*C.f x y) + y*A.testXX w y) = _
    ring
  change deriv (C.quotient P) x =
    (∫ y, S.u y * (y*A.testXX w y) ∂ray)/S.M + C.X x
  obtain ⟨hi,hh⟩ := C.plain_covariance x hw
  erw [(C.quotient_diff P x).2.deriv,integral_congr_ae he,
    integral_add (A.jets_integrable t v x).2 hi,hh]
  rw [add_div,mul_div_cancel_left₀ _ S.M_pos.ne']
  rfl

include hw in
theorem price_plain_correction (x a J : ℝ) :
    A.pricePart t v a x = -a/2*(A.horizontal t v).X x - J/2*(A.horizontal t v).logM x +
      Score.change (A.current t v) a J x / 2 := by
  rw [pricePart,Score.change,A.current_plain t v hw,A.current_plain_derivative t v hw]
  ring

end Stage

end
end LSV.Calibration.CIR
