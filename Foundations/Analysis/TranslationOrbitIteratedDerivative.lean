/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.HigherTranslationDerivatives

/-! Iterated derivatives of a smooth translation orbit stay on the same orbit. -/

open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The order-k derivative of a smooth orbit is the translate of its
order-k derivative at zero. -/
theorem iteratedDeriv_translationOrbit (P : ℝ → X →L[ℝ] X)
    (hAdd : ∀ a b, P (a+b) = (P a).comp (P b)) (u : X) (n : ℕ)
    (h : ContDiff ℝ n (fun t => P t u)) :
    ∀ x, iteratedDeriv n (fun t => P t u) x = P x (iteratedDeriv n (fun t => P t u) 0) := by
  intro x
  let F (t : ℝ) := P t u
  have he : (fun t => F (x+t)) = (P x : X → X) ∘ F := by
    funext t
    change P (x+t) u = P x (P t u)
    rw [hAdd x t,ContinuousLinearMap.comp_apply]
  calc
    iteratedDeriv n F x = iteratedDeriv n (fun t => F (x+t)) 0 := by
      simp only [iteratedDeriv_comp_const_add,add_zero]
    _ = iteratedDeriv n ((P x : X → X) ∘ F) 0 := by rw [he]
    _ = P x (iteratedDeriv n F 0) := by
      simp only [iteratedDeriv_eq_iteratedFDeriv]
      rw [(P x).iteratedFDeriv_comp_left h.contDiffAt (show (n : ℕ∞ω) ≤ n from le_rfl)]
      rfl

/-- Consecutive derivatives of the smooth orbit yield strong generator
identities on their zero-displacement values. -/
theorem hasDerivAt_iteratedDeriv_translationOrbit (P : ℝ → X →L[ℝ] X)
    (hAdd : ∀ a b, P (a+b) = (P a).comp (P b)) (u : X) (n : ℕ)
    (h : ContDiff ℝ (n+1 : ℕ) (fun t => P t u)) :
    HasDerivAt (fun t => P t (iteratedDeriv n (fun s => P s u) 0))
      (iteratedDeriv (n+1) (fun t => P t u) 0) 0 := by
  have h₀ : ContDiff ℝ n (fun t => P t u) := h.of_le (by exact_mod_cast Nat.le_succ n)
  have he := funext (iteratedDeriv_translationOrbit P hAdd u n h₀)
  rw [← he,iteratedDeriv_succ]
  exact ((h.differentiable_iteratedDeriv' n) 0).hasDerivAt

end DufetelleMath.Analysis
