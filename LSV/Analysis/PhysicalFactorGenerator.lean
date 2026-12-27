/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.OriginalWholeSpaceLawEquation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Generator of a test of the physical factor in logarithmic coordinates. -/
set_option autoImplicit false

namespace LSV
noncomputable section

private theorem factor_test_partials (g : ℝ → ℝ) (hg : Differentiable ℝ g) :
    partialX (fun w : ℝ × ℝ => g w.2) = 0 ∧
    partialY (fun w : ℝ × ℝ => g w.2) = (fun w => deriv g w.2) := by
  have hd (w : ℝ × ℝ) :=
    ((hg w.2).hasDerivAt.hasFDerivAt.comp w hasFDerivAt_snd).fderiv
  constructor
  · funext w
    change fderiv ℝ (g ∘ Prod.snd) w (1, 0) = 0
    rw [hd]
    simp
  · funext w
    change fderiv ℝ (g ∘ Prod.snd) w (0, 1) = deriv g w.2
    rw [hd]
    simp

private theorem factor_test_derivatives (f : ℝ → ℝ)
    (hf : ∀ y > 0, DifferentiableAt ℝ f y)
    (hf' : ∀ y > 0, DifferentiableAt ℝ (deriv f) y) :
    let g := fun z : ℝ => f (Real.exp z)
    Differentiable ℝ g ∧
    Differentiable ℝ (deriv g) ∧
    (∀ z, deriv g z = Real.exp z * deriv f (Real.exp z)) ∧
    (∀ z, deriv (deriv g) z =
      Real.exp z * deriv f (Real.exp z) + (Real.exp z)^2 * deriv (deriv f) (Real.exp z)) := by
  intro g
  have hg (z : ℝ) : HasDerivAt g (deriv f (Real.exp z) * Real.exp z) z :=
    (hf _ (Real.exp_pos z)).hasDerivAt.comp z (Real.hasDerivAt_exp z)
  have heq : deriv g = fun z => deriv f (Real.exp z) * Real.exp z :=
    funext fun z => (hg z).deriv
  have hg' (z : ℝ) : HasDerivAt (deriv g)
      (deriv (deriv f) (Real.exp z) * Real.exp z * Real.exp z +
        deriv f (Real.exp z) * Real.exp z) z := by
    rw [heq]
    exact ((hf' _ (Real.exp_pos z)).hasDerivAt.comp z (Real.hasDerivAt_exp z)).mul
      (Real.hasDerivAt_exp z)
  refine ⟨fun z => (hg z).differentiableAt, fun z => (hg' z).differentiableAt,
    fun z => (hg z).deriv.trans (mul_comm _ _), ?_⟩
  intro z
  rw [(hg' z).deriv]
  ring


/-- For factor-only tests the physical drift and variance are those induced
by the original log coefficients; no assumptions on price or rho. -/
theorem physical_factor_generator (d : OriginalLSVCoefficientValues)
    (p : ℝ × (ℝ × ℝ) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ y > 0, DifferentiableAt ℝ f y)
    (hf' : ∀ y > 0, DifferentiableAt ℝ (deriv f) y) (t x z : ℝ) :
    d.wholeSpaceGenerator p (fun w : ℝ × ℝ => f (Real.exp w.2)) (t,(x,z)) =
      (Real.exp z * (d.b (t,z) + d.eta (t,z)^2/2)) * deriv f (Real.exp z) +
      (Real.exp z)^2 * d.eta (t,z)^2/2 * deriv (deriv f) (Real.exp z) := by
  let g := fun w : ℝ => f (Real.exp w)
  obtain ⟨hg, hg', hg₁, hg₂⟩ := factor_test_derivatives f hf hf'
  obtain ⟨hX, hY⟩ := factor_test_partials g hg
  have hYY := (factor_test_partials (deriv g) hg').2
  change d.wholeSpaceGenerator p (fun w : ℝ × ℝ => g w.2) (t,(x,z)) = _
  unfold OriginalLSVCoefficientValues.wholeSpaceGenerator
  rw [hX, hY, hYY]
  have h0X : partialX (0 : ℝ × ℝ → ℝ) (x,z) = 0 := by simp [partialX]
  have h0Y : partialY (0 : ℝ × ℝ → ℝ) (x,z) = 0 := by simp [partialY]
  simp only [h0X, h0Y, Pi.zero_apply, sub_self, mul_zero, zero_div, zero_add]
  rw [hg₁ z, hg₂ z]
  ring

end
end LSV
