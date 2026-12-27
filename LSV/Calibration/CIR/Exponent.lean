/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Differential
import LSV.Calibration.CIR.Suppression

/-!
# Derivative of the reconstructed exponential and uniform centering bounds
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Curve
variable (C : Curve)

def raw (x y : ℝ) := (C.S x).raw (C.Ψ x) y
def slope (x y : ℝ) := (C.D x y - C.grad x)/(C.S x).scale y

theorem raw_measurable (x : ℝ) : Measurable (C.raw x) := (C.S x).raw_measurable _

theorem slope_measurable (x : ℝ) : Measurable (C.slope x) :=
  ((C.borel x).sub measurable_const).div (measurable_const.mul (C.S x).mode.measurable)

theorem grad_bound {K : ℝ} (h : ∀ x, ∀ y > 0, |C.D x y| ≤ K) (x : ℝ) :
    |C.grad x| ≤ K := by
  let S := C.S x
  have hi := S.integrable.mul_bdd (c := K) (C.borel x).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => h x _ hy)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi.norm (S.integrable.mul_const K) ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul,Real.norm_of_nonneg (S.u_pos hy).le]
    exact mul_le_mul_of_nonneg_left (h x y hy) (S.u_pos hy).le
  rw [integral_mul_const,S.probability,one_mul]

theorem slope_bound {K : ℝ} (h : ∀ x, ∀ y > 0, |C.D x y| ≤ K) (x : ℝ) {y : ℝ}
    (hy : 0 < y) : |C.slope x y| ≤ (2*K)/(C.S x).scale y := by
  rw [slope,abs_div,abs_of_pos ((C.S x).scale_pos hy)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (by linarith [h x y hy,C.grad_bound h x])) ((C.S x).scale_pos hy).le

theorem raw_derivative (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => C.raw z y) (C.raw x y*C.slope x y) x := by
  have he : (fun z => C.raw z y) =
      fun z => y^((C.S x).ν-1)*exp (((C.S z).F y-C.Ψ z)/(C.S x).scale y) := by
    funext z
    rw [raw,Slice.raw,Slice.exponent,(C.var x).shape z,C.temp z x,(C.var x).mode z]
    rfl
  rw [he]
  have hd := ((((C.deriv x y hy).sub (C.differential x)).div_const ((C.S x).scale y)).exp).const_mul
    (y^((C.S x).ν-1))
  rw [← mul_assoc] at hd
  exact hd

end Curve

end
end LSV.Calibration.CIR
