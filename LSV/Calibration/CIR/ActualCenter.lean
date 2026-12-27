/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Recenter
import LSV.Calibration.CIR.Lines
import LSV.Calibration.CIR.PriceSquare

/-!
# The centered square and the spatial derivative on the actual finite-rank fibres
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Curve
variable (C : Curve)

theorem H_bound (x : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ y > 0, |C.H x y| ≤ B/(C.S x).scale y := by
  obtain ⟨K,hK,h⟩ := C.bound
  have ht := (C.S x).thermal
  refine ⟨2*K+|C.bias x| *(C.S x).τ,by positivity,fun y hy => ?_⟩
  rw [C.H_eq,add_div]
  refine (abs_add_le _ _).trans (add_le_add (C.slope_bound h x hy) ?_)
  apply (le_div_iff₀ ((C.S x).scale_pos hy)).mpr
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.le ((C.S x).mode.bounds hy).2)
    (abs_nonneg _)

theorem square_integrable (x : ℝ) :
    let S := C.S x
    Integrable (fun y => S.u y*y*S.mode.w y*C.H x y^2) ray := by
  intro S
  obtain ⟨B,hB,h⟩ := C.H_bound x
  have hm := (((S.measurable_u.mul measurable_id).mul S.mode.measurable).mul
    ((C.H_measurable x).pow_const (2:ℕ)))
  refine (((C.var x).inverse_integrable 2).mul_const (B^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  have hw := S.mode.bounds hy
  have hu := S.u_pos hy
  have hr := S.raw_pos S.psi hy
  have hs := S.scale_pos hy
  have he : S.u y*y*S.mode.w y ≤ S.raw S.psi y*(1+y) :=
    (mul_le_of_le_one_right (mul_pos hu hy).le hw.2).trans
      (mul_le_mul (mul_le_of_le_one_left hr.le S.L_le_one) (by linarith) hy.le hr.le)
  have he' : (C.H x y)^2 ≤ (B/S.scale y)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h y hy) _
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_pos hu hy).le hw.1.le) (sq_nonneg _))]
  exact (mul_le_mul he he' (sq_nonneg _) (by positivity)).trans_eq (by rw [div_pow]; unfold S; ring)

def center (x : ℝ) (hw : (C.S x).mode = .weighted) : Center (C.S x) where
  weighted := hw
  H := C.H x
  price := (C.biased_center x).1
  mass := (C.biased_center x).2
  weight := (C.weight_H x).1
  square := C.square_integrable x

theorem center_d (x : ℝ) (hw : (C.S x).mode = .weighted) :
    (C.center x hw).d = C.bias x := by
  change (∫ y, (C.S x).mode.w y*(C.S x).u y*C.H x y ∂ray)/(C.S x).L = _
  rw [(C.weight_H x).2,mul_div_cancel_left₀ _ (C.S x).L_pos.ne']

theorem log_ratio_diff (x : ℝ) (hw : (C.S x).mode = .weighted) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => log ((C.S z).u y / ((C.S z).L * y^((C.S z).ν-1))))
      ((C.center x hw).H y - (C.center x hw).d) x := by
  have he (z : ℝ) : log ((C.S z).u y / ((C.S z).L * y^((C.S z).ν-1))) =
      log ((C.S z).u y) - (log (C.S z).L + log (y^((C.S x).ν-1))) := by
    have hl := (C.S z).L_pos
    rw [(C.var x).shape z,log_div ((C.S z).u_pos hy).ne' (by positivity),
      log_mul hl.ne' (by positivity)]
  simp_rw [he]
  rw [C.center_d,show (C.center x hw).H = C.H x from rfl,
    show C.H x y - C.bias x = C.f x y - -C.shift x by unfold H bias; ring]
  exact (C.log_density_diff x hy).sub ((C.log_L_diff x).add_const _)

def root (x y : ℝ) := √(y*(C.S x).u y/(C.S x).M)

theorem root_diff (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => C.root z y) (C.root x y*C.H x y/2) x := by
  have he (z : ℝ) : exp (log (y*(C.S z).u y/(C.S z).M)/2) = C.root z y := by
    rw [exp_half,exp_log (div_pos (mul_pos hy ((C.S z).u_pos hy)) (C.S z).M_pos)]
    rfl
  have hd := ((C.log_biased_diff x hy).div_const 2).exp
  simp_rw [he] at hd
  rw [mul_div_assoc]
  exact hd

theorem root_energy (x : ℝ) (hw : (C.S x).mode = .weighted) :
    (C.center x hw).X = ∫ y, 4*(C.S x).mode.w y *
      (_root_.deriv (fun z => C.root z y) x)^2 ∂ray := by
  let S := C.S x
  rw [Center.X,← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [(C.root_diff x hy).deriv,root,div_pow,mul_pow,
    sq_sqrt (div_pos (mul_pos hy (S.u_pos hy)) S.M_pos).le,
    show (C.center x hw).H = C.H x from rfl]
  ring

end Curve
end
end LSV.Calibration.CIR
