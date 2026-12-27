/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.NormalizedDerivative

/-!
# The two centering constants of (5.1) are logarithmic derivatives
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Curve
variable (C : Curve)

def logM (x : ℝ) := C.Mx x / (C.S x).M
def H (x y : ℝ) := C.f x y - C.logM x
def bias (x : ℝ) := -C.shift x - C.logM x

theorem H_eq (x y : ℝ) : C.H x y = C.slope x y + C.bias x := by
  unfold H bias f
  ring

theorem H_measurable (x : ℝ) : Measurable (C.H x) :=
  ((C.slope_measurable x).sub measurable_const).sub measurable_const

theorem log_mean_diff (x : ℝ) :
    HasDerivAt (fun z => log (C.S z).M) (C.logM x) x :=
  (C.mean_diff x).2.log (C.S x).M_pos.ne'

theorem log_L_diff (x : ℝ) :
    HasDerivAt (fun z => log (C.S z).L) (-C.shift x) x := by
  convert (C.scale_diff x).log (C.S x).L_pos.ne' using 1
  have := (C.S x).L_pos
  field_simp

theorem log_density_diff (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => log ((C.S z).u y)) (C.f x y) x := by
  convert (C.density_diff x hy).log ((C.S x).u_pos hy).ne' using 1
  rw [mul_div_cancel_left₀ _ ((C.S x).u_pos hy).ne']

theorem log_biased_diff (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => log (y*(C.S z).u y/(C.S z).M)) (C.H x y) x := by
  have he (z : ℝ) : log (y*(C.S z).u y/(C.S z).M) =
      log y + log ((C.S z).u y) - log (C.S z).M := by
    have hu := (C.S z).u_pos hy
    rw [log_div (mul_pos hy hu).ne' (C.S z).M_pos.ne',log_mul hy.ne' hu.ne']
  simp_rw [he]
  exact ((C.log_density_diff x hy).const_add _).sub (C.log_mean_diff x)

theorem biased_center (x : ℝ) :
    Integrable (fun y => (C.S x).u y*y*C.H x y) ray ∧
      (∫ y, (C.S x).u y*y*C.H x y ∂ray) = 0 := by
  have hi := (C.mean_diff x).1
  have hj := (C.S x).first_integrable
  simp only [H,mul_sub]
  refine ⟨hi.sub (hj.mul_const _),?_⟩
  rw [integral_sub hi (hj.mul_const _),integral_mul_const]
  change C.Mx x - (C.S x).M * (C.Mx x / (C.S x).M) = 0
  rw [mul_div_cancel₀ _ (C.S x).M_pos.ne',sub_self]

theorem weighted_center (x : ℝ) :
    let S := C.S x
    Integrable (fun y => S.mode.w y*S.u y*C.slope x y) ray ∧
      (∫ y, S.mode.w y*S.u y*C.slope x y ∂ray) = 0 := by
  intro S
  obtain ⟨K,_,h⟩ := C.bound
  have hi := S.integrable.mul_bdd (c := K) (C.borel x).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => h x _ hy)
  have hj := S.integrable.mul_const (C.grad x)
  have he : (fun y => S.mode.w y*S.u y*C.slope x y) =ᵐ[ray]
      fun y => (S.u y*C.D x y - S.u y*C.grad x)/S.τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hw := (S.mode.bounds hy).1
    have ht := S.thermal
    change S.mode.w y*S.u y*((C.D x y-C.grad x)/(S.τ*S.mode.w y)) = _
    field_simp
  refine ⟨((hi.sub hj).div_const _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div,integral_sub hi hj,integral_mul_const,
    S.probability,one_mul]
  change (C.grad x-C.grad x)/S.τ = 0
  rw [sub_self,zero_div]

theorem weight_H (x : ℝ) :
    let S := C.S x
    Integrable (fun y => S.mode.w y*S.u y*C.H x y) ray ∧
      (∫ y, S.mode.w y*S.u y*C.H x y ∂ray) = S.L * C.bias x := by
  intro S
  obtain ⟨hi,he⟩ := C.weighted_center x
  have hj := S.weighted_integrable
  simp only [C.H_eq,mul_add]
  refine ⟨hi.add (hj.mul_const _),?_⟩
  rw [integral_add hi (hj.mul_const _),he,zero_add,integral_mul_const]
  exact congrArg (· * C.bias x) S.mean_weight

end Curve

end
end LSV.Calibration.CIR
