/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationTriangle

/-!
# A local divergence form identity with zero endpoint traces
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}


theorem in_space : ∀ᵐ x ∂space R, x ∈ Icc (-R) R := ae_restrict_mem measurableSet_Icc

theorem in_box : ∀ᵐ z ∂box T R, z.1 ∈ Ioc 0 T ∧ z.2 ∈ Icc (-R) R :=
  (Measure.quasiMeasurePreserving_fst.ae
    (show ∀ᵐ t ∂times T, t ∈ Ioc 0 T from ae_restrict_mem measurableSet_Ioc)).and
    (Measure.quasiMeasurePreserving_snd.ae in_space)

structure Field (T R : ℝ) where
  val : Site → ℝ
  measurable : Measurable val
  bound : ∃ C : ℝ, ∀ᵐ z ∂box T R, ‖val z‖ ≤ C

instance : CoeFun (Field T R) (fun _ => Site → ℝ) := ⟨Field.val⟩

theorem Field.integrable (f : Field T R) : Integrable f.val (box T R) := by
  obtain ⟨C,hC⟩ := f.bound
  exact Integrable.of_bound f.measurable.aestronglyMeasurable C hC

structure Columns (T R : ℝ) where
  F : Field T R
  H : Field T R
  V : Field T R

def Columns.test (A : Columns T R) (u : ℝ → ℝ) (z : Site) :=
  A.F z*u z.2 + A.H z*deriv u z.2 + A.V z*deriv (deriv u) z.2

structure Layer (T R : ℝ) extends Columns T R where
  U : Field T R
  balance : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → ∀ᵐ t ∂times T,
    (∫ y, U (t,y)*u y ∂space R) = ∫ w in past t, toColumns.test u w ∂box T R
  terminal : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → (∫ w, toColumns.test u w ∂box T R) = 0

def kernel (A : Columns T R) (g : ℝ → ℝ) (x : ℝ) (w : Site) :=
  A.F w*g (x-w.2) - A.H w*deriv g (x-w.2) + A.V w*deriv (deriv g) (x-w.2)

variable {g : ℝ → ℝ}

theorem shift (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    deriv (fun y => g (x-y)) = fun y => -deriv g (x-y) := by
  funext y
  have hh := ((hg.differentiable (by simp) (x-y)).hasDerivAt.comp y
    ((hasDerivAt_id' y).const_sub x))
  simpa only [Function.comp_def,mul_neg_one] using hh.deriv

theorem test_shift (A : Columns T R) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    A.test (fun y => g (x-y)) = kernel A g x := by
  funext w
  rw [Columns.test,shift hg x]
  erw [deriv.neg (f := fun y => deriv g (x-y)),shift hg.deriv' x]
  simp [kernel,sub_eq_add_neg]

theorem kernel_meas (A : Columns T R) (hg : ContDiff ℝ ∞ g) :
    Measurable (Function.uncurry (kernel A g)) := by
  have h := A.H.measurable
  have k := A.F.measurable
  have v := A.V.measurable
  have hm := hg.continuous.measurable
  unfold Function.uncurry kernel
  fun_prop

end Compensation

end
end LSV.Calibration.CIR
