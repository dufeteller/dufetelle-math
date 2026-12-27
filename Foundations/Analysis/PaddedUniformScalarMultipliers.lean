/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Simultaneous bounded scalar representatives of a finite chain, padded by zero. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Choose a finite family of representatives with a common bound, then
extend it by zero to the natural-number indices of Leibniz's rule. -/
theorem exists_paddedUniformScalarMultipliers {Θ : Type*} [TopologicalSpace Θ]
    {s : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (Rel : Fin s → (Θ → BoundedContinuousFunction ℝ ℝ) → Prop)
    (h : ∀ i, ∃ a : Θ → BoundedContinuousFunction ℝ ℝ,
      (∀ t, ‖a t‖ ≤ B) ∧ (∀ x, Continuous (fun t => a t x)) ∧ Rel i a) :
    ∃ a : ℕ → Θ → BoundedContinuousFunction ℝ ℝ,
      (∀ i t, ‖a i t‖ ≤ B) ∧ (∀ i x, Continuous (fun t => a i t x)) ∧ ∀ i : Fin s, Rel i (a i) := by
  choose a ha hC hRel using h
  let p (i : ℕ) : Θ → BoundedContinuousFunction ℝ ℝ := if hi : i < s then a ⟨i,hi⟩ else fun _ => 0
  refine ⟨p,?_,?_,?_⟩
  · intro i t
    by_cases hi : i < s
    · simpa only [p,hi,dite_true] using ha ⟨i,hi⟩ t
    · simpa only [p,hi,dite_false,norm_zero] using hB
  · intro i x
    by_cases hi : i < s
    · simpa only [p,hi,dite_true] using hC ⟨i,hi⟩ x
    · exact (continuous_const : Continuous (fun (_ : Θ) => ((0 : BoundedContinuousFunction ℝ ℝ) x))).congr
        (fun _ => by simp only [p,hi,dite_false])
  · intro i
    simpa only [p,i.isLt,dite_true,Fin.eta] using hRel i

end DufetelleMath.Analysis
