/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualMode
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# A separating algebra of finite cosine sums on the adjoint half-period
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}

abbrev Test := C(↥domain, ℝ)

def wave (b : ℝ → ℝ) (hb : Continuous b) (n : ℤ) : Test :=
  ⟨fun z => b z.val.1 * cos (n*(4*π)*z.val.2),by fun_prop⟩

inductive FiniteModes : Test → Prop
  | one (b : ℝ → ℝ) (h : Continuous b) (n : ℤ) : FiniteModes (wave b h n)
  | plus {f g : Test} : FiniteModes f → FiniteModes g → FiniteModes (f+g)

theorem product (hb : Continuous b) (ha : Continuous a) (n j : ℤ) :
    FiniteModes (wave b hb n * wave a ha j) := by
  let c (t : ℝ) := b t*a t/2
  have hc : Continuous c := by unfold c; fun_prop
  have he : wave b hb n * wave a ha j =
      wave c hc (n+j) + wave c hc (n-j) := by
    ext z
    simp only [wave,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.coe_mk,
      Int.cast_add,Int.cast_sub,c,add_mul,sub_mul,cos_add,cos_sub]
    ring
  rw [he]
  exact .plus (.one ..) (.one ..)

theorem FiniteModes.mul {u v : Test} (hu : FiniteModes u) (hv : FiniteModes v) :
    FiniteModes (u*v) := by
  induction hu with
  | plus _ _ h₁ h₂ =>
    rw [add_mul]
    exact .plus h₁ h₂
  | one b hb n =>
    induction hv with
    | one a ha j => exact product hb ha n j
    | plus _ _ h₁ h₂ =>
      rw [mul_add]
      exact .plus h₁ h₂

def algebra : Subalgebra ℝ Test where
  carrier := {u | FiniteModes u}
  add_mem' hu hv := .plus hu hv
  mul_mem' hu hv := FiniteModes.mul hu hv
  algebraMap_mem' r := by
    have he : algebraMap ℝ Test r = wave (fun _ => r) continuous_const 0 := by
      ext z
      change r = r*cos ((0:ℤ)*(4*π)*z.val.2)
      simp
    rw [he]
    exact FiniteModes.one ..

theorem separates : algebra.SeparatesPoints := by
  intro x y hxy
  by_cases h : x.val.1 = y.val.1
  · refine ⟨wave (fun _ => 1) continuous_const 1,⟨_,FiniteModes.one ..,rfl⟩,?_⟩
    simp only [wave,ContinuousMap.coe_mk,Int.cast_one,one_mul]
    intro he
    have hr (z : domain) : 4*π*z.val.2 ∈ Icc (0:ℝ) π := by
      have hh := z.property.2
      constructor <;> nlinarith [hh.1,hh.2,pi_pos]
    exact hxy (Subtype.ext (Prod.ext h (mul_left_cancel₀ (by positivity : 4*π ≠ 0)
      (injOn_cos (hr x) (hr y) he))))
  refine ⟨wave id continuous_id 0,⟨_,FiniteModes.one ..,rfl⟩,?_⟩
  simpa [wave] using h

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
