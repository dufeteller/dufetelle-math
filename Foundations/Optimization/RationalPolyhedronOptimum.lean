/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Optimization.RationalFaceApproximation
import Mathlib.Analysis.SpecificLimits.Basic

/-! A rational optimum for a linear objective on a compact rational polyhedron. -/

open Filter Set
open scoped BigOperators Topology

namespace DufetelleMath.Optimization

variable {I J : Type*} [Finite I] [Fintype J]

/-- Every linear objective that attains its maximum on a rational polyhedron
attains that same value at a rational point. -/
theorem exists_rat_isMaxOn_rationalPolyhedron_of_attains
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℝ)
    {x : J → ℝ} (hx : x ∈ rationalPolyhedron A b)
    (hmax : IsMaxOn (fun v => dot c v) (rationalPolyhedron A b) x) :
    ∃ z : J → ℚ, (fun j => (z j : ℝ)) ∈ rationalPolyhedron A b ∧
      dot c (fun j => (z j : ℝ)) = dot c x := by
  obtain ⟨z, hz, _⟩ := exists_rat_seq_same_affine_face A b x hx
  let y : J → ℝ := fun j => z 0 j
  have hy : y ∈ rationalPolyhedron A b := by
    intro i
    change (∑ j, (A i j : ℝ) * (z 0 j : ℝ)) ≤ (b i : ℝ)
    exact_mod_cast (hz 0 i).1
  refine ⟨z 0, hy, le_antisymm (hmax hy) ?_⟩
  let step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let w (n : ℕ) (j : J) : ℝ := x j + step n * (x j - y j)
  have hstep : Tendsto step atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw : Tendsto w atTop (𝓝 x) := tendsto_pi_nhds.mpr fun j => by
    simpa [w] using (tendsto_const_nhds (x := x j)).add
      (hstep.mul (tendsto_const_nhds (x := x j - y j)))
  have hrow (row : J → ℝ) (n : ℕ) :
      dot row (w n) = dot row x + step n * (dot row x - dot row y) := by
    change (∑ j, row j * (x j + step n * (x j - y j))) =
      (∑ j, row j * x j) + step n * ((∑ j, row j * x j) - ∑ j, row j * y j)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hevent : ∀ᶠ n in atTop, w n ∈ rationalPolyhedron A b := by
    change ∀ᶠ n in atTop, ∀ i, dot (fun j => (A i j : ℝ)) (w n) ≤ (b i : ℝ)
    rw [eventually_all]
    intro i
    let row : J → ℝ := fun j => A i j
    by_cases h : dot row x = (b i : ℝ)
    · have hq : dot row y = (b i : ℝ) := by
        have hcast := (hz 0 i).2.mpr h
        unfold dot row y
        exact_mod_cast hcast
      exact Eventually.of_forall fun n => by
        change dot row (w n) ≤ (b i : ℝ)
        rw [hrow, h, hq, sub_self, mul_zero, add_zero]
    · have hh : Tendsto (fun n => dot row (w n)) atTop (𝓝 (dot row x)) :=
        tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (tendsto_pi_nhds.mp hw j)
      exact (hh.eventually_lt tendsto_const_nhds (lt_of_le_of_ne (hx i) h)).mono fun _ hn => hn.le
  obtain ⟨n, hn⟩ := hevent.exists
  have hm := hmax hn
  change dot c (w n) ≤ dot c x at hm
  rw [hrow] at hm
  have hstep_pos : 0 < step n := by dsimp [step]; positivity
  exact le_of_not_gt fun hlt => by linarith [mul_pos hstep_pos (sub_pos.mpr hlt)]

/-- A nonempty compact rational polyhedron has a rational maximizer of any linear objective. -/
theorem exists_rat_isMaxOn_rationalPolyhedron
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℝ)
    (hc : IsCompact (rationalPolyhedron A b)) (hn : (rationalPolyhedron A b).Nonempty) :
    ∃ z : J → ℚ, (fun j => (z j : ℝ)) ∈ rationalPolyhedron A b ∧
      IsMaxOn (fun v => dot c v) (rationalPolyhedron A b) (fun j => (z j : ℝ)) := by
  have hcont : Continuous fun v : J → ℝ => dot c v :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn hn hcont.continuousOn
  obtain ⟨q, hq, he⟩ := exists_rat_isMaxOn_rationalPolyhedron_of_attains A b c hx hm
  exact ⟨q, hq, fun y hy => (hm hy).trans_eq he.symm⟩

end DufetelleMath.Optimization
