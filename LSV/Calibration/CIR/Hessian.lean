/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.NormalizedDerivative
import LSV.Calibration.CIR.Lines

/-!
# Second variation of the conditional partition in an arbitrary direction
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Curve
variable (C : Curve)

theorem centered_D (x : ℝ) :
    let S := C.S x
    Integrable (fun y => S.u y*(C.D x y-C.grad x)) ray ∧
      (∫ y, S.u y*(C.D x y-C.grad x) ∂ray) = 0 := by
  intro S
  obtain ⟨K,_,h⟩ := C.bound
  have hi := S.integrable.mul_bdd (c := K) (C.borel x).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => h x _ hy)
  have hj := S.integrable.mul_const (C.grad x)
  simp only [mul_sub]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,integral_mul_const,S.probability,one_mul]
  exact sub_self _

def curvature (P : Probe) (x y : ℝ) := (C.S x).u y *
  (P.d x y + (C.D x y-C.grad x)^2/(C.S x).scale y)

theorem second_diff (P : Probe) (h : P.f = C.D) (x : ℝ) :
    Integrable (C.curvature P x) ray ∧
      HasDerivAt C.grad (∫ y, C.curvature P x y ∂ray) x := by
  have he (y : ℝ) : C.curvature P x y =
      C.transport P x y + C.shift x*((C.S x).u y*(C.D x y-C.grad x)) -
        C.grad x*((C.S x).u y*C.f x y) := by
    unfold curvature transport f slope
    rw [h]
    ring
  obtain ⟨hi,hd⟩ := C.average_diff P x
  obtain ⟨hj,hj'⟩ := C.centered_D x
  obtain ⟨hk,hk'⟩ := C.normalized x
  have hm := hi.fun_add (hj.const_mul (C.shift x))
  rw [show C.curvature P x = _ from funext he]
  refine ⟨hm.sub (hk.const_mul _),?_⟩
  rw [integral_sub hm (hk.const_mul _),integral_add hi (hj.const_mul _),
    integral_const_mul,integral_const_mul,hj',hk',mul_zero,mul_zero,add_zero,sub_zero]
  rwa [show C.grad = C.average P by unfold grad average; rw [h]]

end Curve

open V5 (boundedTest)
open LSV.Interval (testDx testDx_spec)

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (t : Ioi (0:ℝ)) (v : ι → ℝ)

def linearTest (x : ℝ) (e : ι → ℝ) : Curve.Probe where
  f _ y := A.z e x y
  d _ _ := 0
  mf _ := A.continuous_z.measurable.comp
    ((measurable_const (a := ((⟨1,by exact (one_pos : (0:ℝ) < 1)⟩ : Ioi (0:ℝ)),e,x))).prodMk measurable_id)
  md _ := measurable_const
  derivative _ _ _ := hasDerivAt_const _ _
  bound := by
    refine ⟨|A.cap e|+1,by positivity,fun _ y hy => ⟨?_,?_⟩⟩
    · exact (A.bound e x y).trans ((le_abs_self _).trans ((le_add_of_nonneg_right
        zero_le_one).trans (le_mul_of_one_le_right (by positivity) (by linarith))))
    rw [abs_zero]
    positivity

def spatialTest (v : ι → ℝ) : Curve.Probe where
  f x y := A.dx v (x,y)
  d x y := testDx (A.dx v) (x,y)
  mf _ := (A.dx v).property.1.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  md _ := (testDx (A.dx v)).property.1.continuous.measurable.comp
    (measurable_const.prodMk measurable_id)
  derivative _ _ _ := testDx_spec _ _ _
  bound := by
    let B := ‖boundedTest (A.dx v)‖ + ‖boundedTest (testDx (A.dx v))‖ + 1
    have hB : 0 < B := by unfold B; positivity
    refine ⟨B,hB,fun x y hy => ?_⟩
    have hh := le_mul_of_one_le_right hB.le (by linarith : 1 ≤ 1+y)
    have h₁ : ‖boundedTest (A.dx v)‖ ≤ B := by
      unfold B
      linarith [norm_nonneg (boundedTest (testDx (A.dx v)))]
    have h₂ : ‖boundedTest (testDx (A.dx v))‖ ≤ B := by
      unfold B
      linarith [norm_nonneg (boundedTest (A.dx v))]
    exact ⟨((boundedTest (A.dx v)).norm_coe_le_norm (x,y)).trans (h₁.trans hh),
      ((boundedTest (testDx (A.dx v))).norm_coe_le_norm (x,y)).trans (h₂.trans hh)⟩

theorem psi_hessian (x : ℝ) (e : ι → ℝ) (s : ℝ) :
    let C := A.along t v x e
    let S := C.S s
    HasDerivAt C.grad (∫ y, S.u y*((A.z e x y-C.grad s)^2/(S.τ*S.mode.w y)) ∂ray) s := by
  intro C S
  have hd := (C.second_diff (A.linearTest x e) rfl s).2
  simp only [Curve.curvature,linearTest,zero_add] at hd
  exact hd

theorem psi_dxx (x : ℝ) :
    let C := A.horizontal t v
    HasDerivAt C.grad (∫ y, C.curvature (A.spatialTest v) x y ∂ray) x :=
  ((A.horizontal t v).second_diff (A.spatialTest v) rfl x).2

end Stage

end
end LSV.Calibration.CIR
