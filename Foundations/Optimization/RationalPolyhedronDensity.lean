/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Optimization.RationalAffineDensity
import Foundations.Optimization.RationalCertificate

/-! Rational approximation within the same active face of a rational polyhedron. -/

open Filter
open scoped BigOperators Topology

namespace DufetelleMath.Optimization

/-- Rational points approximate a real point of a rational polyhedron while retaining
exactly its tight defining inequalities. -/
theorem exists_rat_seq_same_affine_face {I J : Type*} [Finite I] [Fintype J]
    (A : I → J → ℚ) (b : I → ℚ) (x : J → ℝ)
    (hx : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) :
    ∃ z : ℕ → J → ℚ,
      (∀ k i, (∑ j, A i j * z k j) ≤ b i ∧
        ((∑ j, A i j * z k j) = b i ↔ (∑ j, (A i j : ℝ) * x j) = (b i : ℝ))) ∧
      Tendsto (fun k j => (z k j : ℝ)) atTop (𝓝 x) := by
  let Tight := {i : I // (∑ j, (A i j : ℝ) * x j) = (b i : ℝ)}
  obtain ⟨z, heq, hz⟩ := exists_rat_seq_of_affine_equalities
    (fun i : Tight => A i.1) (fun i : Tight => b i.1) x fun i => i.2
  have hn : ∀ᶠ n in atTop, ∀ i, (∑ j, A i j * z n j) ≤ b i ∧
      ((∑ j, A i j * z n j) = b i ↔ (∑ j, (A i j : ℝ) * x j) = (b i : ℝ)) := by
    rw [eventually_all]
    intro i
    by_cases h : (∑ j, (A i j : ℝ) * x j) = (b i : ℝ)
    · exact Eventually.of_forall fun n => ⟨(heq n ⟨i, h⟩).le, fun _ => h, fun _ => heq n ⟨i, h⟩⟩
    · have ht : Tendsto (fun n => ∑ j, (A i j : ℝ) * (z n j : ℝ)) atTop
          (𝓝 (∑ j, (A i j : ℝ) * x j)) :=
        tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (tendsto_pi_nhds.mp hz j)
      filter_upwards [ht.eventually_lt tendsto_const_nhds (lt_of_le_of_ne (hx i) h)] with n hn
      have hh : (∑ j, A i j * z n j) < b i := by exact_mod_cast hn
      exact ⟨hh.le, fun he => (hh.ne he).elim, fun he => (h he).elim⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  exact ⟨fun n => z (n + N), fun n => hN _ (Nat.le_add_left N n), hz.comp (tendsto_add_atTop_nat N)⟩

end DufetelleMath.Optimization
