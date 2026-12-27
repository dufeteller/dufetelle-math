/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorSpatial

/-!
# First and second derivatives of the translated product tests
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open Tensor (Regular)
open FirstMoment.Young (coordinate view)
variable {P : Parameters} {D : Market} {a s X Y : ℝ}

namespace Window
variable (W : Window P R)

variable (J : Dynamics D) (n : ℕ) {p : Point} {z : Cell}


def move (f u : ℝ → ℝ) (X x : ℝ) := f x*u (x-X)

theorem move_reg (hf : Regular f) (hu : ContDiff ℝ ∞ u) (X : ℝ) : Regular (move f u X) :=
  ⟨hf.1.mul (hu.comp (contDiff_id.sub contDiff_const)),hf.2.mul_right⟩

theorem move_diff (hf : Regular f) (hu : ContDiff ℝ ∞ u) (X x : ℝ) :
    deriv (move f u X) x = deriv f x*u (x-X) + f x*deriv u (x-X) := by
  have hd := ((hu.differentiable (by simp) (x-X)).hasDerivAt.comp x
    ((hasDerivAt_id x).sub_const X))
  simpa only [mul_one,Function.comp_apply,id_eq] using!
    (((hf.1.differentiable (by simp) x).hasDerivAt.mul hd).deriv)

theorem move_dd (hf : Regular f) (hu : ContDiff ℝ ∞ u) (X x : ℝ) :
    deriv (deriv (move f u X)) x =
      deriv (deriv f) x*u (x-X) + 2*deriv f x*deriv u (x-X) +
        f x*deriv (deriv u) (x-X) := by
  have he : deriv (move f u X) = move (deriv f) u X + move f (deriv u) X :=
    funext (move_diff hf hu X)
  rw [he,deriv_add ((move_reg hf.slope hu X).1.differentiable (by simp) x)
    ((move_reg hf hu.deriv' X).1.differentiable (by simp) x),
    move_diff hf.slope hu,move_diff hf hu.deriv']
  ring

theorem move_pos (Y : ℝ) : interior (move W.h.w (bump n) Y) :=
  tsupport_mul_subset_left.trans W.pos

def probe (z : Cell) :=
  test P (move_reg W.f.reg (rise_smooth n) z.1)
    (move_reg W.h.reg (kernel_reg n).1 z.2) (W.move_pos n z.2)

theorem probe_value (p : Point) (z : Cell) :
    W.U n p z = p.1*(W.probe n z).val p.2 := by
  simp only [U,base,e,j,weight,probe,test,tensor,move,Function.comp_apply]
  ring

theorem replace_drift (y Y : ℝ) :
    drift P y * deriv (move W.h.w (bump n) Y) (coordinate P y) =
      W.b y * deriv (move W.h.w (bump n) Y) (coordinate P y) := by
  by_cases h : coordinate P y ∈ tsupport W.h.w
  · rw [W.eq y h]
  have he : coordinate P y ∉ tsupport (deriv (move W.h.w (bump n) Y)) :=
    fun hh => h (tsupport_mul_subset_left (tsupport_deriv_subset hh))
  rw [image_eq_zero_of_notMem_tsupport he,mul_zero,mul_zero]

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
