/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorCharacteristics

/-!
# Price primitive, flux and lower order terms before averaging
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


def e (p : Point) (z : Cell) := rise n (p.2.1-z.1)
def k (p : Point) (z : Cell) := bump n (p.2.1-z.1)
def k₁ (p : Point) (z : Cell) := deriv (bump n) (p.2.1-z.1)

def j (P : Parameters) (n : ℕ) (p : Point) (z : Cell) := bump n (coordinate P p.2.2-z.2)
def j₁ (P : Parameters) (n : ℕ) (p : Point) (z : Cell) := deriv (bump n) (coordinate P p.2.2-z.2)
def j₂ (P : Parameters) (n : ℕ) (p : Point) (z : Cell) :=
  deriv (deriv (bump n)) (coordinate P p.2.2-z.2)

def ξ (p : Point) := W.f.w p.2.1
def ξ₁ (p : Point) := deriv W.f.w p.2.1
def ξ₂ (p : Point) := deriv (deriv W.f.w) p.2.1
def η (p : Point) := W.h.w (coordinate P p.2.2)
def η₁ (p : Point) := deriv W.h.w (coordinate P p.2.2)
def η₂ (p : Point) := deriv (deriv W.h.w) (coordinate P p.2.2)

def base (p : Point) := p.1*W.weight p.2
def mass (p : Point) := W.base p*√(J.a p)
def U (p : Point) (z : Cell) := W.base p*e n p z*j P n p z
def UY (p : Point) (z : Cell) := -(W.base p*e n p z*j₁ P n p z)
def A (p : Point) (z : Cell) := W.base p*k n p z*j P n p z
def V (p : Point) (z : Cell) := p.1*J.a p*W.weight p.2*k n p z*j P n p z
def VX (p : Point) (z : Cell) := -(p.1*J.a p*W.weight p.2*k₁ n p z*j P n p z)
def G (p : Point) (z : Cell) := p.1*J.b p*W.weight p.2*k n p z*j P n p z

def tilt (p : Point) :=
  p.1*W.ξ p*(W.b p.2.2*W.η p + W.η₁ p) + p.1*J.b p*W.ξ₁ p*W.η p

def residual (p : Point) (z : Cell) := W.tilt J p*e n p z*j P n p z
def flux (p : Point) (z : Cell) :=
  W.UY n p z - 2*(W.G J n p z + W.residual J n p z)
def fluxY (p : Point) (z : Cell) :=
  W.base p*e n p z*j₂ P n p z +
    2*((p.1*J.b p*W.weight p.2*k n p z + W.tilt J p*e n p z)*j₁ P n p z)

def low (p : Point) :=
  2*W.weight p.2 +
  p.1*J.a p*(W.ξ₂ p-W.ξ₁ p)*W.η p +
  p.1*W.ξ p*(2*W.b p.2.2*W.η₁ p+W.η₂ p) +
  2*(p.1*J.b p*W.ξ₁ p*W.η₁ p)
def high (p : Point) :=
  p.1*J.a p*(2*W.ξ₁ p-W.ξ p)*W.η p + 2*(p.1*J.b p*W.ξ p*W.η₁ p)
def source (p : Point) (z : Cell) :=
  (W.low J p*e n p z + W.high J p*k n p z)*j P n p z

def rate (p : Point) (z : Cell) :=
  W.fluxY J n p z + W.source J n p z - W.VX J n p z

def extra (P : Parameters) (C : ℝ) (p : Point) (z : Cell) := C*J.r p*j P n p z

def density (p : Point) (z : Cell) := W.mass J p * product n (view P p.2) z

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
