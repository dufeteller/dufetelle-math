/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorSource

/-!
# Derivatives in the two observation variables and boundary traces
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


theorem reflection {h : ℝ → ℝ} {a b d : ℝ} (hd : HasDerivAt h d (a-b)) :
    HasDerivAt (fun z => h (a-z)) (-d) b := by
  simpa only [Function.comp_def,id_eq,mul_neg,mul_one] using!
    hd.comp b ((hasDerivAt_id b).const_sub a)

theorem diffX (p : Point) (X Y : ℝ) :
    HasDerivAt (fun x => W.U n p (x,Y)) (-W.A n p (X,Y)) X := by
  convert (((reflection (a := p.2.1) (b := X) (rise_deriv n _)).const_mul
    (W.base p)).mul_const (j P n p (X,Y))) using 1
  · rfl
  unfold A k
  ring

theorem diffV (p : Point) (X Y : ℝ) :
    HasDerivAt (fun x => W.V J n p (x,Y)) (W.VX J n p (X,Y)) X := by
  have hd := (kernel_reg n).1.differentiable (by simp) (p.2.1-X)
  convert (((reflection hd.hasDerivAt).const_mul
    (p.1*J.a p*W.weight p.2)).mul_const (j P n p (X,Y))) using 1
  · rfl
  unfold VX k₁
  ring

theorem diffY (p : Point) (X Y : ℝ) :
    HasDerivAt (fun y => W.U n p (X,y)) (W.UY n p (X,Y)) Y := by
  have hd := (kernel_reg n).1.differentiable (by simp) (coordinate P p.2.2-Y)
  convert (reflection hd.hasDerivAt).const_mul (W.base p*e n p (X,Y)) using 1
  · rfl
  unfold UY j₁
  ring

theorem diffFlux (p : Point) (X Y : ℝ) :
    HasDerivAt (fun y => W.flux J n p (X,y)) (W.fluxY J n p (X,Y)) Y := by
  have hd := reflection ((kernel_reg n).1.differentiable (by simp)
    (coordinate P p.2.2-Y)).hasDerivAt
  have he := reflection ((kernel_reg n).slope.1.differentiable (by simp)
    (coordinate P p.2.2-Y)).hasDerivAt
  convert ((he.const_mul (W.base p*e n p (X,Y))).neg.sub
    (((hd.const_mul (p.1*J.b p*W.weight p.2*k n p (X,Y))).add
      (hd.const_mul (W.tilt J p*e n p (X,Y)))).const_mul 2)) using 1
  · rfl
  unfold fluxY j₁ j₂
  ring

theorem traceV (p : Point) (h : X = -R ∨ X = R) (Y : ℝ) :
    W.V J n p (X,Y) = 0 := by
  unfold V weight k
  linear_combination (p.1*J.a p*W.h.w (coordinate P p.2.2)*j P n p (X,Y))
    * side W.f n p.2.1 h

theorem traceU (p : Point) (X : ℝ) (h : Y = -R ∨ Y = R) :
    W.U n p (X,Y) = 0 := by
  unfold U base weight j
  linear_combination (p.1*W.f.w p.2.1*e n p (X,Y)) * side W.h n (coordinate P p.2.2) h

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
