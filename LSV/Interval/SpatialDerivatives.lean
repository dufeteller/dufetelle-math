/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SpatialPartition

/-!
# First and second price derivatives of the scaled log-partition

The first price derivative is a conditional mean. The second derivative
adds the conditional variance of the first derivative of the tilt.
All unscaled derivatives are taken at fixed time and parameter.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

theorem testDx_exp (f : smoothCompactTests) (z : ℝ × ℝ) :
    testDx (exponentialTest f) z = exp (f z) * testDx f z :=
  (testDx_spec (exponentialTest f) z.1 z.2).unique
    ((testDx_spec f z.1 z.2).exp.sub_const 1)

theorem testDxx_exp (f : smoothCompactTests) (z : ℝ × ℝ) :
    testDx (testDx (exponentialTest f)) z =
      exp (f z) * (testDx (testDx f) z + (testDx f z)^2) := by
  have he := (testDx_spec (testDx (exponentialTest f)) z.1 z.2)
  simp_rw [testDx_exp] at he
  have hh := he.unique ((testDx_spec f z.1 z.2).exp.mul (testDx_spec (testDx f) z.1 z.2))
  rw [hh]
  ring

theorem testDx_potential {d : Model} {ι : Type*} [Fintype ι] (φ : ι → InteriorTest d)
    (v : ι → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    testDx (potentialTest φ v s) z = potentialTest (fun i => (φ i).dx) v s z := by
  have he := testDx_spec (potentialTest φ v s) z.1 z.2
  simp_rw [potentialTest_apply] at he
  have hh := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (testDx_spec (φ i).φ z.1 z.2).const_mul (v i))
  rw [potentialTest_apply]
  exact he.unique (hh.div_const s)

namespace Family
variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d}
  (A : Family P ι) (φ : ι → InteriorTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

include hφ in
theorem relative_average (x : ℝ) (h : ℝ → ℝ) :
    (∫ y, exp (potentialTest φ v A.scale (x,y)) * h y ∂(A.fibre 0 0).law) =
      A.relativePartition v x * ∫ y, h y ∂(A.fibre v x).law := by
  rw [Fibre.average,Fibre.average,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hz : potentialTest φ v A.scale (x,y) = A.z v x y := by
    simp only [potentialTest_apply,z,hφ,InteriorTest.bounded_apply]
  have h₀ : (A.fibre 0 0).exponent y + A.z v x y = (A.fibre v x).exponent y := by
    simp only [Fibre.exponent,fibre,z,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_div]
    ring
  dsimp only [Fibre.u,relativePartition]
  rw [hz,← mul_assoc,div_mul_eq_mul_div,← exp_add,h₀]
  have h₁ := (A.fibre v x).Z_pos
  have h₂ := (A.fibre 0 0).Z_pos
  field_simp

def firstMean (x : ℝ) :=
  ∫ y, testDx (potentialTest φ v A.scale) (x,y) ∂(A.fibre v x).law

def secondMean (x : ℝ) :=
  let f := potentialTest φ v A.scale
  ∫ y, testDx (testDx f) (x,y) + (testDx f (x,y))^2 ∂(A.fibre v x).law

include hφ in
theorem relative_dx (x : ℝ) :
    HasDerivAt (A.relativePartition v)
      (A.relativePartition v x * A.firstMean φ v x) x := by
  let f := exponentialTest (potentialTest φ v A.scale)
  have he : projectTest (A.fibre 0 0).law (testDx f) x =
      A.relativePartition v x * A.firstMean φ v x := by
    simp only [projectTest,f,testDx_exp]
    exact A.relative_average φ hφ v x _
  have hh := (projectTest_derivative (A.fibre 0 0).law f x).add_const 1
  rw [he] at hh
  exact hh.congr_of_eventuallyEq (Eventually.of_forall (A.relative_formula φ hφ v))

include hφ in
theorem relative_dxx (x : ℝ) :
    HasDerivAt (deriv (A.relativePartition v))
      (A.relativePartition v x * A.secondMean φ v x) x := by
  let f := exponentialTest (potentialTest φ v A.scale)
  have he : projectTest (A.fibre 0 0).law (testDx (testDx f)) x =
      A.relativePartition v x * A.secondMean φ v x := by
    simp only [projectTest,f,testDxx_exp]
    exact A.relative_average φ hφ v x _
  have hh := projectTest_derivative (A.fibre 0 0).law (testDx f) x
  rw [he] at hh
  apply hh.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro u
  rw [show A.relativePartition v =
    fun x => projectTest (A.fibre 0 0).law f x + 1 from funext (A.relative_formula φ hφ v)]
  exact ((projectTest_derivative _ _ _).add_const _).deriv

include hφ in
theorem spatial_dx (x : ℝ) :
    deriv (A.deviation v) x = A.scale * A.firstMean φ v x := by
  have hp := A.relative_positive v x
  have he := ((A.relative_dx φ hφ v x).log hp.ne').const_mul A.scale
  rw [mul_div_cancel_left₀ _ hp.ne'] at he
  exact (he.congr_of_eventuallyEq (Eventually.of_forall (A.deviation_formula v))).deriv

include hφ in
theorem spatial_dxx (x : ℝ) :
    deriv (deriv (A.deviation v)) x =
      A.scale * (A.secondMean φ v x - (A.firstMean φ v x)^2) := by
  have hp := A.relative_positive v x
  have h₁ := A.relative_dx φ hφ v x
  have h₂ := A.relative_dxx φ hφ v x
  have he : deriv (A.deviation v) =
      fun u => A.scale * ((deriv (A.relativePartition v) / A.relativePartition v) u) := by
    funext u
    rw [A.spatial_dx φ hφ,Pi.div_apply,(A.relative_dx φ hφ v u).deriv,
      mul_div_cancel_left₀ _ (A.relative_positive v u).ne']
  rw [he,((h₂.div h₁ hp.ne').const_mul A.scale).deriv,h₁.deriv]
  field_simp

end Family
end
end LSV.Interval
