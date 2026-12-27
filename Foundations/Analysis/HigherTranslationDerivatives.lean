/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TranslationGeneratorBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Higher regularity of translation orbits from their generators. -/

open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A smooth orbit at the identity has the same regularity at every
translation parameter, by the group identity. -/
theorem contDiff_translationOrbit_of_contDiffAt (P : ℝ → X →L[ℝ] X)
    (hAdd : ∀ a b, P (a+b) = (P a).comp (P b)) (u : X) {n : ℕ∞ω}
    (h : ContDiffAt ℝ n (fun t => P t u) 0) : ContDiff ℝ n (fun t => P t u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hs : ContDiffAt ℝ n (fun t : ℝ => t-x) x := contDiffAt_id.sub contDiffAt_const
  have h₀ : ContDiffAt ℝ n (fun t => P t u) (x-x) := by rwa [sub_self]
  have h₁ := (P x).contDiff.contDiffAt.comp x (h₀.comp x (f := fun t : ℝ => t-x) hs)
  have he (t : ℝ) : P x (P (t-x) u) = P t u := by
    change ((P x).comp (P (t-x))) u = _
    rw [← hAdd,show x+(t-x) = t by ring]
  simpa only [Function.comp_def,he] using h₁

/-- A finite chain of strong derivatives at zero yields the whole
smooth orbit and identifies each iterated derivative as a translated state. -/
theorem contDiff_translationOrbit_of_derivativeChain (P : ℝ → X →L[ℝ] X)
    (hAdd : ∀ a b, P (a+b) = (P a).comp (P b)) (u : ℕ → X) (n : ℕ)
    (hCont : ∀ k ≤ n, Continuous (fun t => P t (u k)))
    (h : ∀ k < n, HasDerivAt (fun t => P t (u k)) (u (k+1)) 0) :
    ContDiff ℝ n (fun t => P t (u 0)) ∧
      ∀ k ≤ n, iteratedDeriv k (fun t => P t (u 0)) = fun t => P t (u k) := by
  induction n generalizing u with
  | zero =>
    refine ⟨contDiff_zero.mpr (hCont _ le_rfl),?_⟩
    intro k hk
    simp [Nat.eq_zero_of_le_zero hk]
  | succ n ih =>
    let v (k : ℕ) := u (k+1)
    have hd (x : ℝ) : HasDerivAt (fun t => P t (u 0)) (P x (v 0)) x :=
      hasDerivAt_translationOrbit P hAdd _ _ (h 0 (Nat.zero_lt_succ _)) x
    have de : deriv (fun t => P t (u 0)) = fun t => P t (v 0) := funext fun x => (hd x).deriv
    have hr := ih v (fun k hk => hCont (k+1) (Nat.succ_le_succ hk))
      (fun k hk => h (k+1) (Nat.succ_lt_succ hk))
    refine ⟨?_,?_⟩
    · have hs : ((n+1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω)+1 := by norm_cast
      rw [hs,contDiff_succ_iff_deriv,de]
      exact ⟨fun x => (hd x).differentiableAt,by simp,hr.1⟩
    · intro k hk
      cases k with
      | zero => simp
      | succ k =>
        rw [iteratedDeriv_succ',de,hr.2 k (Nat.le_of_succ_le_succ hk)]

end DufetelleMath.Analysis
