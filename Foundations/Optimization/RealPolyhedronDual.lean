/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Optimization.FinitelyGeneratedCone
import Foundations.Optimization.LinearCertificate
import Mathlib.Analysis.SpecificLimits.Basic

/-! Supporting normals and exact dual costs for real finite linear inequalities. -/

open Set Filter
open scoped BigOperators Topology

namespace DufetelleMath.Optimization

private noncomputable def generatedProperCone {I E : Type*} [Fintype I] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (v : I → E) : ProperCone ℝ E where
  carrier := generatedConeSet v
  zero_mem' := ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    exact ⟨fun i => a i + b i, fun i => add_nonneg (ha i) (hb i),
      by simp [add_smul, Finset.sum_add_distrib, hx, hy]⟩
  smul_mem' := by
    rintro c x ⟨w, hw, hx⟩
    refine ⟨fun i => (c : ℝ) * w i, fun i => mul_nonneg c.property (hw i), ?_⟩
    simp [mul_smul, ← Finset.smul_sum, hx]
  isClosed' := isClosed_generatedConeSet v

variable {I J : Type*} [Finite I] [Fintype J]

private theorem real_coordinate_dual_eval [DecidableEq J] (f : (J → ℝ) →L[ℝ] ℝ) (x : J → ℝ) :
    f x = ∑ j, x j * f (Pi.single j 1) := by
  classical
  have he : x = ∑ j, x j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  conv_lhs => rw [he]
  simp [smul_eq_mul]

/-- At a real optimum the objective is a nonnegative linear combination of
the tight constraint normals. -/
theorem exists_real_active_dual
    (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ) {x : J → ℝ}
    (hx : x ∈ {v | ∀ i, dot (A i) v ≤ b i})
    (hmax : IsMaxOn (fun v => dot c v) ({v | ∀ i, dot (A i) v ≤ b i}) x) :
    let Active := {i : I // (∑ j, A i j * x j) = b i}
    letI : Fintype Active := Fintype.ofFinite Active
    ∃ (w : Active → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ j, ∑ i, w i * A i.1 j = c j := by
  classical
  dsimp only
  let Active := {i : I // (∑ j, A i j * x j) = b i}
  let _ : Fintype Active := Fintype.ofFinite Active
  let C := generatedProperCone (fun i : Active => A i.1)
  have hc : c ∈ C := by
    by_contra hn
    obtain ⟨f, hf, hneg⟩ := C.hyperplane_separation_point hn
    let d : J → ℝ := fun j => -f (Pi.single j 1)
    have hdir (a : J → ℝ) : dot a d = -f a := by
      rw [real_coordinate_dual_eval]
      simp [dot, d, mul_neg, Finset.sum_neg_distrib]
    have hnrow (i : Active) : A i.1 ∈ C := by
      refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
      · by_cases h : j = i <;> simp [h]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji]
        · simp
    let step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have step_pos (n : ℕ) : 0 < step n := by dsimp [step]; positivity
    let y (n : ℕ) (j : J) : ℝ := x j + step n * d j
    have hstep : Tendsto step atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hy : Tendsto y atTop (𝓝 x) := tendsto_pi_nhds.mpr fun j => by
      simpa [y] using (tendsto_const_nhds (x := x j)).add
        (hstep.mul (tendsto_const_nhds (x := d j)))
    have hrow (c' : J → ℝ) (n : ℕ) : dot c' (y n) = dot c' x + step n * dot c' d := by
      simp only [dot, y, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have hevent : ∀ᶠ n in atTop, y n ∈ {v | ∀ i, dot (A i) v ≤ b i} := by
      change ∀ᶠ n in atTop, ∀ i, dot (A i) (y n) ≤ b i
      rw [eventually_all]
      intro i
      by_cases hi : dot (A i) x = b i
      · have hfac : dot (A i) d ≤ 0 := by
          rw [hdir]
          exact neg_nonpos.mpr (hf _ (hnrow ⟨i, hi⟩))
        exact Eventually.of_forall fun n => by
          rw [hrow, hi]
          have := mul_nonpos_of_nonneg_of_nonpos (step_pos n).le hfac
          linarith
      · have ht : Tendsto (fun n => dot (A i) (y n)) atTop (𝓝 (dot (A i) x)) :=
          tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (tendsto_pi_nhds.mp hy j)
        exact (ht.eventually_lt tendsto_const_nhds (lt_of_le_of_ne (hx i) hi)).mono fun _ hn => hn.le
    obtain ⟨n, hy⟩ := hevent.exists
    have hm : dot c (y n) ≤ dot c x := hmax hy
    rw [hrow, hdir] at hm
    have hpos := mul_pos (step_pos n) (neg_pos.mpr hneg)
    linarith
  obtain ⟨w, hw, he⟩ := hc
  refine ⟨w, hw, fun j => ?_⟩
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he j

variable [Fintype I]

/-- Finite real linear programming duality at any attained primal maximum. -/
theorem exists_real_optimal_dual (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ) {x : J → ℝ}
    (hx : ∀ i, dot (A i) x ≤ b i)
    (hm : IsMaxOn (dot c) {v | ∀ i, dot (A i) v ≤ b i} x) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ transposeMultiply A y = c ∧ dot y b = dot c x := by
  classical
  obtain ⟨w, hw, hcomp⟩ := exists_real_active_dual A b c hx hm
  let active (i : I) := (∑ j, A i j * x j) = b i
  let _ : Fintype {i // active i} := Fintype.ofFinite {i // active i}
  let y (i : I) := if hi : active i then w ⟨i, hi⟩ else 0
  have hy (i : I) : 0 ≤ y i := by
    by_cases h : active i
    · simpa [y, h] using hw ⟨i, h⟩
    · simp [y, h]
  have hsum (f : I → ℝ) : ∑ i, y i * f i = ∑ i : {i // active i}, w i * f i.1 := by
    symm
    calc
      _ = ∑ i ∈ Finset.univ.filter active, y i * f i := by
        apply Finset.sum_bij (fun i _ => i.1)
        · intro i _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
        · intro i _ j _ hij
          exact Subtype.ext hij
        · intro i hi
          exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
        · intro i _
          simp [y, i.property]
      _ = ∑ i, y i * f i := Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
        have hni : ¬active i := by simpa using hi
        simp [y, hni]
  have he : transposeMultiply A y = c := by
    funext j
    simpa only [transposeMultiply, mul_comm (A _ j) (y _), hsum (fun i => A i j)] using hcomp j
  refine ⟨y, hy, he, ?_⟩
  rw [← he, dot_transposeMultiply]
  simp only [dot, hsum]
  exact Finset.sum_congr rfl fun i _ => by rw [show multiply A x i.1 = b i.1 from i.property]

end DufetelleMath.Optimization
