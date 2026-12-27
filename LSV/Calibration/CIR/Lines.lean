/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Differential
import LSV.Calibration.V5.Spatial

/-!
# Application to all dual lines and to the ambient price coordinate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

theorem Variation.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : X → Slice} {f : Y → X} {x : Y} (H : Variation S (f x)) (h : ContinuousAt f x) :
    Variation (S ∘ f) x where
  shape := fun z => H.shape (f z)
  mode := fun z => H.mode (f z)
  thermal := H.thermal.comp h
  sections := fun y hy => (H.sections y hy).comp h
  tail := by
    obtain ⟨K,hK⟩ := H.tail
    exact ⟨K,h.eventually hK⟩
  edge := by
    intro hw ψ hp
    obtain ⟨r,hr,he⟩ := H.edge hw ψ hp
    exact ⟨r,hr,h.eventually he⟩

open V5 (boundedTest spatial spatial_apply)
open LSV.Interval (testDx testDx_spec)

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (t : Ioi (0:ℝ)) (v : ι → ℝ)

def dx (v : ι → ℝ) := testDx (spatial A.test v 1)

theorem z_dx (x y : ℝ) : HasDerivAt (fun z => A.z v z y) (A.dx v (x,y)) x := by
  have he : (fun z => A.z v z y) = fun z => spatial A.test v 1 (z,y) := by
    funext z
    rw [spatial_apply,div_one]
    rfl
  rw [he]
  exact testDx_spec _ _ _

def horizontal : Curve where
  S := fun x => A.slice (t,v,x)
  D := fun x y => A.dx v (x,y)
  borel := fun x => (A.dx v).property.1.continuous.measurable.comp
    (measurable_const.prodMk measurable_id)
  var := fun x => Variation.comp (f := fun z => (t,v,z)) (A.variation _) (by fun_prop)
  temp := fun _ _ => rfl
  deriv := fun x y _ => (A.z_dx v x y).sub_const (A.U.U y)
  bound := ⟨‖boundedTest (A.dx v)‖+1,by positivity,fun x y _ =>
    ((boundedTest (A.dx v)).norm_coe_le_norm (x,y)).trans (le_add_of_nonneg_right zero_le_one)⟩

def along (x : ℝ) (e : ι → ℝ) : Curve where
  S := fun s => A.slice (t,v+s • e,x)
  D := fun _ y => A.z e x y
  borel := fun _ => A.continuous_z.measurable.comp
    ((measurable_const (a := (t,e,x))).prodMk measurable_id)
  var := fun s => Variation.comp (f := fun r : ℝ => (t,v+r • e,x))
    (A.variation _) (by fun_prop)
  temp := fun _ _ => rfl
  deriv := by
    intro s y _
    have he : (fun r : ℝ => (A.slice (t,v+r • e,x)).F y) =
        fun r : ℝ => A.z v x y + r*A.z e x y - A.U.U y := by
      funext r
      change A.z (v+r • e) x y - A.U.U y = _
      simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
        Finset.sum_add_distrib,Finset.mul_sum]
    rw [he]
    simpa only [one_mul] using ((((hasDerivAt_id' s).mul_const (A.z e x y)).const_add
      (A.z v x y)).sub_const (A.U.U y))
  bound := ⟨|A.cap e|+1,by positivity,fun _ y _ =>
    (A.bound e x y).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

theorem psi_dx (x : ℝ) :
    HasDerivAt (fun z => (A.slice (t,v,z)).psi) (A.mean (boundedTest (A.dx v)) (t,v,x)) x :=
  (A.horizontal t v).differential x

theorem psi_line (x : ℝ) (e : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (A.slice (t,v+r • e,x)).psi)
      (∫ y, (A.slice (t,v+s • e,x)).u y * A.z e x y ∂ray) s :=
  (A.along t v x e).differential s

end Stage

end
end LSV.Calibration.CIR
