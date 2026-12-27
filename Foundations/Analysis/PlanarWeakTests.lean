/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Planar Weak Tests -/

open MeasureTheory Set Filter
open scoped ContDiff
namespace LSV
noncomputable section

section

-- Preserve the normed-space instance in the historical test-space definition.
attribute [local instance 2000] InnerProductSpace.toNormedSpace

/-- Every smooth compactly supported test is included, not a selected family
whose density would need to be an additional analytic premise. -/
def smoothCompactTests : Submodule ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' r φ hφ := ⟨contDiff_const.smul hφ.1, by
    convert hφ.2.smul_left (f := fun _ => r) using 1⟩

end

instance : CoeFun smoothCompactTests (fun _ => (ℝ × ℝ) → ℝ) := ⟨fun φ => φ.val⟩

def smoothTestValue : smoothCompactTests →ₗ[ℝ] ((ℝ × ℝ) → ℝ) :=
  smoothCompactTests.subtype

/-- The derivative of a test is the actual Frechet derivative in direction v. -/
def smoothTestDerivative (v : ℝ × ℝ) :
    smoothCompactTests →ₗ[ℝ] ((ℝ × ℝ) → ℝ) where
  toFun φ x := fderiv ℝ (φ : (ℝ × ℝ) → ℝ) x v
  map_add' φ ψ := by
    funext x
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v)
      (fderiv_add (φ.property.1.differentiable (by simp) x)
        (ψ.property.1.differentiable (by simp) x))
  map_smul' r φ := by
    funext x
    simp only [RingHom.id_apply]
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v)
      (fderiv_const_smul (φ.property.1.differentiable (by simp) x) r)

theorem smooth_test_derivative_integrable (μ : Measure (ℝ × ℝ))
    (p : (ℝ × ℝ) → ℝ) (hp : Integrable p μ)
    (v : ℝ × ℝ) (φ : smoothCompactTests) :
    Integrable (fun x => p x*smoothTestDerivative v φ x) μ := by
  have hs : ContDiff ℝ ∞ (smoothTestDerivative v φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hk : HasCompactSupport (smoothTestDerivative v φ) := φ.property.2.fderiv_apply ℝ v
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hs.continuous
  exact hp.mul_bdd hs.continuous.aestronglyMeasurable (ae_of_all _ hC)

end
end LSV
