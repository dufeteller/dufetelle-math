/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorTransform
import LSV.Calibration.V5.ModelDates

/-!
# The V5 generator on CIR probes for arbitrary loadings
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.CIRLoading (data index variance)
open V5.Solution (observe)
open LSV.Interval (Cylinder Model Point Balance DominatedLimit ColumnLimit testDx testDy testDx_spec testDy_spec)
open FactorProbe HestonPreparation
open Sequence.Limit (reaction)
namespace Loading

variable {F : V5.CIRLoading.Inputs} {A : V5.Target (data F)} {U : V5.Potential (data F)}
  {E : V5.Directions (data F)} {B : V5.Bounds U E} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} (S : V5.Solution A B μ Q) {r s t : ℝ}


def params (F : V5.CIRLoading.Inputs) : Parameters := ⟨F.κ,F.θ,F.σ,F.hk,F.ht,F.hs⟩

theorem action {d : V5.Data} {p : Cylinder → ℝ} (s : ℝ) (f : smoothCompactTests) (w : Point) :
    d.action p (probe s f) w =
      value s w.2.2 * d.action p f w +
      (-s*value s w.2.2)*d.transport p f w +
      (s^2*value s w.2.2)*d.curvature f w := by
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
  change d.action p g (t,x,y) = _
  simp only [V5.Data.action,V5.Data.transport,V5.Data.curvature,hx',hy',hx,hy,hxx,hxy,hyy]
  ring


end Loading


end
end LSV.Calibration.CIR
