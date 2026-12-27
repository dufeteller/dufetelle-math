/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Differentiation
import LSV.Calibration.CIR.Center

/-!
# Normalized density, conditional mean and logarithmic derivatives
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Curve
variable (C : Curve)

def Probe.one : Probe where
  f _ _ := 1
  d _ _ := 0
  mf _ := measurable_const
  md _ := measurable_const
  derivative x _ _ := hasDerivAt_const x _
  bound := ⟨1,one_pos,fun _ y hy => by rw [abs_one,abs_zero]; constructor <;> linarith⟩

def Probe.factor : Probe where
  f _ y := y
  d _ _ := 0
  mf _ := measurable_id
  md _ := measurable_const
  derivative x _ _ := hasDerivAt_const x _
  bound := ⟨1,one_pos,fun _ y hy => by rw [abs_of_pos hy,abs_zero]; constructor <;> linarith⟩

def shift (x : ℝ) := ∫ y, (C.S x).u y * C.slope x y ∂ray
def f (x y : ℝ) := C.slope x y - C.shift x

theorem shift_eq (x : ℝ) :
    C.shift x = (C.S x).L * ∫ y, C.flow Probe.one x y ∂ray := by
  simp only [shift,Slice.u,flow,Probe.one,mul_one,mul_zero,add_zero,raw,Ψ,mul_assoc,
    integral_const_mul]

theorem scale_diff (x : ℝ) :
    HasDerivAt (fun z => (C.S z).L) (-(C.S x).L * C.shift x) x := by
  have hp : C.mass Probe.one x ≠ 0 := by
    simp only [mass,Probe.one,mul_one,raw,Ψ]
    exact (inv_pos.mp (C.S x).L_pos).ne'
  have he (z : ℝ) : (C.S z).L = (C.mass Probe.one z)⁻¹ := by
    simp only [mass,Probe.one,mul_one,raw,Ψ,Slice.L]
  rw [C.shift_eq]
  simp_rw [he]
  convert (C.differentiate Probe.one x).2.inv hp using 1
  ring

theorem density_diff (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => (C.S z).u y) ((C.S x).u y*C.f x y) x := by
  convert (C.scale_diff x).mul (C.raw_derivative x hy) using 1
  · rfl
  unfold Slice.u f raw Ψ
  ring

def average (P : Probe) (x : ℝ) := ∫ y, (C.S x).u y * P.f x y ∂ray

def transport (P : Probe) (x y : ℝ) :=
  (C.S x).u y * (C.f x y * P.f x y + P.d x y)

theorem transport_eq (P : Probe) (x y : ℝ) :
    C.transport P x y = (C.S x).L * C.flow P x y -
      ((C.S x).L*C.shift x)*(C.raw x y*P.f x y) := by
  unfold transport flow f Slice.u raw Ψ
  ring

theorem average_diff (P : Probe) (x : ℝ) :
    Integrable (C.transport P x) ray ∧
    HasDerivAt (C.average P) (∫ y, C.transport P x y ∂ray) x := by
  have he : C.average P = fun z => (C.S z).L * C.mass P z := by
    funext z
    simp only [average,Slice.u,mul_assoc,integral_const_mul,mass,raw,Ψ]
  obtain ⟨hi,hd⟩ := C.differentiate P x
  have hj := C.mass_integrable P x
  rw [show C.transport P x = _ from funext (C.transport_eq P x),he]
  refine ⟨(hi.const_mul _).sub (hj.const_mul _),?_⟩
  rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  convert (C.scale_diff x).mul hd using 1
  unfold mass
  ring

def Mx (x : ℝ) := ∫ y, (C.S x).u y * y * C.f x y ∂ray

theorem mean_diff (x : ℝ) : Integrable (fun y => (C.S x).u y * y * C.f x y) ray ∧
    HasDerivAt (fun z => (C.S z).M) (C.Mx x) x := by
  have he : C.transport Probe.factor x = fun y => (C.S x).u y * y * C.f x y := by
    funext y
    simp only [transport,Probe.factor]
    ring
  have hh := C.average_diff Probe.factor x
  rw [he] at hh
  exact hh

theorem normalized (x : ℝ) :
    Integrable (fun y => (C.S x).u y * C.f x y) ray ∧
      (∫ y, (C.S x).u y * C.f x y ∂ray) = 0 := by
  have hh := C.average_diff Probe.one x
  have he : C.average Probe.one = fun _ => 1 := by
    funext z
    simp only [average,Probe.one,mul_one,Slice.probability]
  rw [he] at hh
  have h₁ : C.transport Probe.one x = fun y => (C.S x).u y * C.f x y := by
    funext y
    simp only [transport,Probe.one,mul_one,add_zero]
  rw [h₁] at hh
  exact ⟨hh.1,hh.2.unique (hasDerivAt_const x (1:ℝ))⟩

end Curve

end
end LSV.Calibration.CIR
