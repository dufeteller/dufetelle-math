/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Occupation
import LSV.Interval.FactorOnly

/-!
# Factor-only Laplace probes and their joint generator
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (Point Model Cylinder testDx testDy testDx_spec testDy_spec)
open scoped ContDiff
namespace FactorProbe
variable {D : Market} {P : Parameters} {s : ℝ} {p : Cylinder → ℝ}


def value (s y : ℝ) := exp (-(y*s))

def probe (s : ℝ) (f : smoothCompactTests) : smoothCompactTests :=
  ⟨fun z => value s z.2 * f z, (show ContDiff ℝ ∞ (fun z : ℝ × ℝ => value s z.2)
    by unfold value; fun_prop).mul f.property.1,f.property.2.mul_left⟩

theorem derivative (s y : ℝ) : HasDerivAt (value s) (-s*value s y) y := by
  rw [show -s*value s y = exp (-(y*s))*(-(1*s)) by unfold value; ring]
  exact ((hasDerivAt_id' y).mul_const s).neg.exp

def flux (D : Market) (P : Parameters) (p : Cylinder → ℝ) (f : smoothCompactTests) (w : Point) :=
  (D.data P).b w * f w.2 + (D.data P).eta w^2 * testDy f w.2 +
    Physical.covariance D P p w * testDx f w.2

def vertical (D : Market) (P : Parameters) (f : smoothCompactTests) (w : Point) :=
  (D.data P).eta w^2/2 * f w.2

theorem probe_action (s : ℝ) (f : smoothCompactTests) (w : Point) :
    Physical.action D P p (probe s f) w =
      value s w.2.2 * Physical.action D P p f w +
      (-s*value s w.2.2)*flux D P p f w +
      (s^2*value s w.2.2)*vertical D P f w := by
  let g := probe s f
  have hx (x y : ℝ) : testDx g (x,y) = value s y * testDx f (x,y) :=
    (testDx_spec g x y).unique ((testDx_spec f x y).const_mul (value s y))
  have hy (x y : ℝ) : testDy g (x,y) =
      -s*value s y * f (x,y) + value s y * testDy f (x,y) :=
    (testDy_spec g x y).unique ((derivative s y).mul (testDy_spec f x y))
  have hxx (x y : ℝ) : testDx (testDx g) (x,y) = value s y * testDx (testDx f) (x,y) := by
    have he := testDx_spec (testDx g) x y
    simp only [hx] at he
    exact he.unique ((testDx_spec (testDx f) x y).const_mul (value s y))
  have hxy (x y : ℝ) : testDy (testDx g) (x,y) =
      -s*value s y * testDx f (x,y) + value s y * testDy (testDx f) (x,y) := by
    have he := testDy_spec (testDx g) x y
    simp only [hx] at he
    exact he.unique ((derivative s y).mul (testDy_spec (testDx f) x y))
  have hyy (x y : ℝ) : testDy (testDy g) (x,y) =
      -s*(-s*value s y) * f (x,y) + -s*value s y * testDy f (x,y) +
      (-s*value s y * testDy f (x,y) + value s y * testDy (testDy f) (x,y)) := by
    have he := testDy_spec (testDy g) x y
    simp only [hy] at he
    exact he.unique ((((derivative s y).const_mul (-s)).mul (testDy_spec f x y)).add
      ((derivative s y).mul (testDy_spec (testDy f) x y)))
  rcases w with ⟨t,x,y⟩
  have hx' (a : smoothCompactTests) : V5.dx a = testDx a := rfl
  have hy' (a : smoothCompactTests) : V5.dy a = testDy a := rfl
  change Physical.action D P p g (t,x,y) = _
  simp only [Physical.action,flux,vertical,hx',hy',hx,hy,hxx,hxy,hyy]
  ring

end FactorProbe
end
end LSV.Calibration.CIR
