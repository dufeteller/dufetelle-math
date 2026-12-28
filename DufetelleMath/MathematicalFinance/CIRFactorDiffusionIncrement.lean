/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerVerticalCurrent
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The diffusion square increment and half its Euler derivative in the factor current. -/

open Set
open scoped ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {T A B : ℝ}

local notation "Θ" => Icc (0 : ℝ) T

namespace IsCIRFactorCoefficient

variable {f g : Icc (0 : ℝ) T → ℝ → ℝ}

theorem mono (hf : IsCIRFactorCoefficient f A) (h : A ≤ B) :
    IsCIRFactorCoefficient f B :=
  ⟨hf.smooth,hf.nonneg.trans h,fun t y hy => (hf.bound t y hy).trans h,hf.time⟩

theorem const (a : ℝ) : IsCIRFactorCoefficient (T := T) (fun _ _ => a) ‖a‖ :=
  ⟨fun _ => contDiffOn_const,norm_nonneg a,fun _ _ _ => le_rfl,fun _ _ => continuous_const⟩

theorem mul (hf : IsCIRFactorCoefficient f A) (hg : IsCIRFactorCoefficient g B) :
    IsCIRFactorCoefficient (fun t y => f t y * g t y) (A*B) :=
  ⟨fun t => (hf.smooth t).mul (hg.smooth t),mul_nonneg hf.nonneg hg.nonneg,
    fun t y hy => (norm_mul _ _).le.trans
      (mul_le_mul (hf.bound t y hy) (hg.bound t y hy) (norm_nonneg _) hf.nonneg),
    fun y hy => (hf.time y hy).mul (hg.time y hy)⟩

theorem add (hf : IsCIRFactorCoefficient f A) (hg : IsCIRFactorCoefficient g B) :
    IsCIRFactorCoefficient (fun t y => f t y + g t y) (A+B) :=
  ⟨fun t => (hf.smooth t).add (hg.smooth t),add_nonneg hf.nonneg hg.nonneg,
    fun t y hy => (norm_add_le _ _).trans (add_le_add (hf.bound t y hy) (hg.bound t y hy)),
    fun y hy => (hf.time y hy).add (hg.time y hy)⟩

theorem sub (hf : IsCIRFactorCoefficient f A) (hg : IsCIRFactorCoefficient g B) :
    IsCIRFactorCoefficient (fun t y => f t y - g t y) (A+B) :=
  ⟨fun t => (hf.smooth t).sub (hg.smooth t),add_nonneg hf.nonneg hg.nonneg,
    fun t y hy => (norm_sub_le _ _).trans (add_le_add (hf.bound t y hy) (hg.bound t y hy)),
    fun y hy => (hf.time y hy).sub (hg.time y hy)⟩

end IsCIRFactorCoefficient

/-- The extra square volatility. -/
noncomputable def cirFactorDiffusionIncrement (ξ : ℝ) (e : Θ → ℝ → ℝ) (t : Θ) (y : ℝ) : ℝ :=
  ξ^2*((1+e t y)^2-1)

/-- Half the Euler derivative of the square volatility increment. -/
noncomputable def cirFactorEulerIncrement (ξ : ℝ) (e : Θ → ℝ → ℝ) (t : Θ) (y : ℝ) : ℝ :=
  ξ^2*((1+e t y)*(y*deriv (e t) y))

/-- The Euler term is evaluated on the open half-line. -/
theorem cirFactorEulerIncrement_eq (ξ : ℝ) {e : Θ → ℝ → ℝ}
    (he : IsCIRFactorCoefficient e A) (t : Θ) (y : ℝ) (hy : 0 < y) :
    cirFactorEulerIncrement ξ e t y = y * deriv (cirFactorDiffusionIncrement ξ e t) y / 2 := by
  have hd : DifferentiableAt ℝ (e t) y :=
    (((he.smooth t) y hy).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)
  have d := ((((hd.hasDerivAt.const_add 1).pow 2).sub_const 1).const_mul (ξ^2)).deriv
  unfold cirFactorDiffusionIncrement cirFactorEulerIncrement
  simp only [Pi.pow_apply] at d
  rw [d]
  ring

/-- Uniform bound for both coefficient increments, including the derivative
without any demand on the unweighted derivative at the origin. -/
theorem cirFactorDiffusionIncrement_bounds (ξ : ℝ) {e : Θ → ℝ → ℝ}
    (he : IsCIRFactorCoefficient e A)
    (hb : ∀ t y, 0 < y → ‖y*deriv (e t) y‖ ≤ A)
    (hc : ∀ y, 0 < y → Continuous (fun t => y*deriv (e t) y)) :
    IsCIRFactorCoefficient (cirFactorDiffusionIncrement ξ e) (ξ^2*((2+A)*A)) ∧
    IsCIRFactorCoefficient (cirFactorEulerIncrement ξ e) (ξ^2*((2+A)*A)) := by
  have hd : IsCIRFactorCoefficient (fun t y => y*deriv (e t) y) A :=
    ⟨fun t => contDiffOn_id.mul ((he.smooth t).deriv_of_isOpen isOpen_Ioi (by simp)),
      he.nonneg,hb,hc⟩
  have hξ : IsCIRFactorCoefficient (T := T) (fun _ _ => ξ^2) (ξ^2) :=
    (IsCIRFactorCoefficient.const _).mono (by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])
  have h₁ : IsCIRFactorCoefficient (T := T) (fun _ _ => 1) 2 :=
    (IsCIRFactorCoefficient.const _).mono (by norm_num)
  have h₂ : IsCIRFactorCoefficient (T := T) (fun _ _ => 2) 2 :=
    (IsCIRFactorCoefficient.const _).mono (by norm_num)
  have eq : cirFactorDiffusionIncrement ξ e = fun t y => ξ^2*((2+e t y)*e t y) := by
    funext t y
    unfold cirFactorDiffusionIncrement
    ring
  rw [eq]
  exact ⟨hξ.mul ((h₂.add he).mul he),hξ.mul ((h₁.add he).mul hd)⟩

end DufetelleMath.MathematicalFinance
