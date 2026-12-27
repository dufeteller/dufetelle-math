/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TensorExtension

/-!
# Second order product rule for the joint generator and an exhausting column
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open LSV.Interval (Point Cylinder Model testDx testDy testDx_spec testDy_spec)
open SmoothCut (θ C)
namespace Tensor
variable {D : Market} {P : Parameters} {n : ℕ} {u v : ℝ → ℝ} {ν y : ℝ}


def probe (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (G : smoothCompactTests) :
    smoothCompactTests :=
  ⟨fun z => u z.1*v z.2*G z,
    ((hu.comp contDiff_fst).mul (hv.comp contDiff_snd)).mul G.property.1,
    G.property.2.mul_left⟩

def generator (D : Market) (P : Parameters) (p : Cylinder → ℝ)
    (u v : ℝ → ℝ) (w : Point) :=
  u w.2.1*deriv v w.2.2 * (D.data P).b w +
  u w.2.1*deriv (deriv v) w.2.2 * ((D.data P).eta w^2/2) +
  (deriv (deriv u) w.2.1*v w.2.2 * (Physical.price D p w/2) +
    deriv u w.2.1*v w.2.2 * (-(Physical.price D p w/2))) +
  deriv u w.2.1*deriv v w.2.2 * Physical.covariance D P p w

def horizontal (D : Market) (P : Parameters) (p : Cylinder → ℝ)
    (u v : ℝ → ℝ) (w : Point) :=
  deriv u w.2.1*v w.2.2 * Physical.price D p w +
    u w.2.1*deriv v w.2.2 * Physical.covariance D P p w

def vertical (D : Market) (P : Parameters) (p : Cylinder → ℝ)
    (u v : ℝ → ℝ) (w : Point) :=
  u w.2.1*deriv v w.2.2 * (D.data P).eta w^2 +
    deriv u w.2.1*v w.2.2 * Physical.covariance D P p w

theorem action (D : Market) (P : Parameters) (p : Cylinder → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (G : smoothCompactTests) (w : Point) :
    Physical.action D P p (probe hu hv G) w =
      u w.2.1*v w.2.2 * Physical.action D P p G w +
      generator D P p u v w * G w.2 +
      horizontal D P p u v w * testDx G w.2 +
      vertical D P p u v w * testDy G w.2 := by
  let g := probe hu hv G
  have du (x : ℝ) := (hu.differentiable (by simp) x).hasDerivAt
  have dv (y : ℝ) := (hv.differentiable (by simp) y).hasDerivAt
  have du' (x : ℝ) := ((show ContDiff ℝ ∞ (deriv u) from hu.deriv').differentiable (by simp) x).hasDerivAt
  have dv' (y : ℝ) := ((show ContDiff ℝ ∞ (deriv v) from hv.deriv').differentiable (by simp) y).hasDerivAt
  have hx (x y : ℝ) : testDx g (x,y) =
      deriv u x*v y*G (x,y)+u x*v y*testDx G (x,y) :=
    (testDx_spec g x y).unique (((du x).mul_const (v y)).mul (testDx_spec G x y))
  have hy (x y : ℝ) : testDy g (x,y) =
      u x*deriv v y*G (x,y)+u x*v y*testDy G (x,y) :=
    (testDy_spec g x y).unique (((dv y).const_mul (u x)).mul (testDy_spec G x y))
  have hxx (x y : ℝ) := testDx_spec (testDx g) x y
  have hxy (x y : ℝ) := testDy_spec (testDx g) x y
  have hyy (x y : ℝ) := testDy_spec (testDy g) x y
  rcases w with ⟨t,x,y⟩
  specialize hxx x y
  specialize hxy x y
  specialize hyy x y
  simp only [hx] at hxx hxy
  simp only [hy] at hyy
  have he := hxx.unique ((((du' x).mul_const (v y)).mul (testDx_spec G x y)).add
    (((du x).mul_const (v y)).mul (testDx_spec (testDx G) x y)))
  have hf := hxy.unique ((((dv y).const_mul (deriv u x)).mul (testDy_spec G x y)).add
    (((dv y).const_mul (u x)).mul (testDy_spec (testDx G) x y)))
  have hh := hyy.unique ((((dv' y).const_mul (u x)).mul (testDy_spec G x y)).add
    (((dv y).const_mul (u x)).mul (testDy_spec (testDy G) x y)))
  have hx' (a : smoothCompactTests) : V5.dx a = testDx a := rfl
  have hy' (a : smoothCompactTests) : V5.dy a = testDy a := rfl
  change Physical.action D P p g (t,x,y) = _
  simp only [Physical.action,generator,horizontal,vertical,hx',hy',hx,hy,he,hf,hh]
  ring

end Tensor

end
end LSV.Calibration.CIR
