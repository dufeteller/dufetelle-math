/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PastTests
import LSV.Calibration.V5.BarrierTest

/-!
# Action of the V5 field on products of test functions
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}


open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (PastEvent compact_lift)
variable {L : ProbabilityMeasure (Paths d.T)}

open LSV.Interval (InteriorTest testDx_spec testDy_spec)
namespace Data
variable (d : Data) (p : Cylinder → ℝ) (f : smoothCompactTests)
def transport (w : Point) :=
  d.b w * f w.2 + d.eta w^2 * dy f w.2 + d.covariance p w * dx f w.2

def curvature (w : Point) := d.eta w^2 / 2 * f w.2

end Data

theorem Equation.products (h : Equation H B μ Q p C) (f : smoothCompactTests) :
    Integrable (d.action p f) (d.scalarModel.occupation p) ∧
    Integrable (d.transport p f) (d.scalarModel.occupation p) ∧
    Integrable (d.curvature f) (d.scalarModel.occupation p) := by
  obtain ⟨_,hb,he,hc⟩ := h.coefficients
  exact ⟨h.action_integrable f,((times_test hb f).add (times_test he (dy f))).add
    (times_test hc (dx f)),times_test (he.div_const 2) f⟩

variable (f : smoothCompactTests) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
  (hs : tsupport k ⊆ d.I)

theorem product_action (p : Cylinder → ℝ) (w : Point) :
    d.action p (InteriorTest.product (d := d.scalarModel) f hk hs).φ w =
      k w.2.2 * d.action p f w + deriv k w.2.2 * d.transport p f w +
      deriv (deriv k) w.2.2 * d.curvature f w := by
  let g := InteriorTest.product (d := d.scalarModel) f hk hs
  have hd (y : ℝ) := (hk.differentiable (by simp) y).hasDerivAt
  have hd' (y : ℝ) := ((contDiff_infty_iff_deriv.mp hk).2.differentiable (by simp) y).hasDerivAt
  have hx (x y : ℝ) : g.dx.φ (x,y) = k y * dx f (x,y) :=
    (testDx_spec g.φ x y).unique ((testDx_spec f x y).const_mul (k y))
  have hy (x y : ℝ) : g.dy.φ (x,y) = deriv k y * f (x,y) + k y * dy f (x,y) :=
    (testDy_spec g.φ x y).unique ((hd y).mul (testDy_spec f x y))
  have hxx (x y : ℝ) : g.dx.dx.φ (x,y) = k y * dx (dx f) (x,y) := by
    have he := testDx_spec g.dx.φ x y
    simp only [hx] at he
    exact he.unique ((testDx_spec (dx f) x y).const_mul (k y))
  have hxy (x y : ℝ) : g.dx.dy.φ (x,y) =
      deriv k y * dx f (x,y) + k y * dy (dx f) (x,y) := by
    have he := testDy_spec g.dx.φ x y
    simp only [hx] at he
    exact he.unique ((hd y).mul (testDy_spec (dx f) x y))
  have hyy (x y : ℝ) : g.dy.dy.φ (x,y) =
      deriv (deriv k) y * f (x,y) + deriv k y * dy f (x,y) +
      (deriv k y * dy f (x,y) + k y * dy (dy f) (x,y)) := by
    have he := testDy_spec g.dy.φ x y
    simp only [hy] at he
    exact he.unique (((hd' y).mul (testDy_spec f x y)).add
      ((hd y).mul (testDy_spec (dy f) x y)))
  rcases w with ⟨t,x,y⟩
  change d.action p g.φ (t,x,y) = _
  change d.b (t,x,y) * g.dy.φ (x,y) + d.eta (t,x,y) ^ 2 / 2 * g.dy.dy.φ (x,y) +
    (d.variance p (t,x,y) / 2 * g.dx.dx.φ (x,y) + (-(d.variance p (t,x,y) / 2)) * g.dx.φ (x,y)) +
    d.covariance p (t,x,y) * g.dx.dy.φ (x,y) = _
  simp only [Data.action,Data.transport,Data.curvature,hx,hy,hxx,hxy,hyy]
  ring

end
end LSV.Calibration.V5
