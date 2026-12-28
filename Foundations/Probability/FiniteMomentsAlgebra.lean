/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Closure of finite moment bounds under algebraic operations. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- Membership in all finite moment spaces. -/
def HasAllFiniteMoments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ

namespace HasAllFiniteMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

theorem const [IsFiniteMeasure μ] (c : ℝ) : HasAllFiniteMoments μ (fun _ : Ω => c) :=
  fun _ _ => memLp_const _

theorem add (hf : HasAllFiniteMoments μ f) (hg : HasAllFiniteMoments μ g) :
    HasAllFiniteMoments μ (f+g) :=
  fun p hp => (hf p hp).add (hg p hp)

theorem sub (hf : HasAllFiniteMoments μ f) (hg : HasAllFiniteMoments μ g) :
    HasAllFiniteMoments μ (f-g) :=
  fun p hp => (hf p hp).sub (hg p hp)

theorem mul (hf : HasAllFiniteMoments μ f) (hg : HasAllFiniteMoments μ g) :
    HasAllFiniteMoments μ (f*g) := by
  intro p hp
  have hq : 2*p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
  have hInv : (2*p)⁻¹ = p⁻¹/2 := by
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),div_eq_mul_inv,mul_comm]
  have : ENNReal.HolderTriple (2*p) (2*p) p := ⟨by rw [hInv,ENNReal.add_halves]⟩
  exact (hf _ hq).mul (hg _ hq)

theorem pow [IsFiniteMeasure μ] (hf : HasAllFiniteMoments μ f) (n : ℕ) :
    HasAllFiniteMoments μ (f^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact const 1
  | succ n hn =>
    rw [pow_succ]
    exact hn.mul hf

end HasAllFiniteMoments

end DufetelleMath.Probability
