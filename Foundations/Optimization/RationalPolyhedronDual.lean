import Foundations.Optimization.FinitelyGeneratedCone
import Foundations.Optimization.RationalFaceApproximation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact dual multipliers on the active inequalities of a rational polyhedron. -/

open Filter Set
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

private theorem coordinate_dual_eval [DecidableEq J] (f : (J → ℝ) →L[ℝ] ℝ) (x : J → ℝ) :
    f x = ∑ j, x j * f (Pi.single j 1) := by
  classical
  have he : x = ∑ j, x j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  conv_lhs => rw [he]
  simp [smul_eq_mul]

/-- At a real optimum the objective is a nonnegative linear combination of
the tight constraint normals. -/
theorem exists_nonnegative_active_dual
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℝ) {x : J → ℝ}
    (hx : x ∈ rationalPolyhedron A b)
    (hmax : IsMaxOn (fun v => dot c v) (rationalPolyhedron A b) x) :
    let Active := {i : I // (∑ j, (A i j : ℝ) * x j) = (b i : ℝ)}
    letI : Fintype Active := Fintype.ofFinite Active
    ∃ (w : Active → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ j, ∑ i, w i * (A i.1 j : ℝ) = c j := by
  classical
  dsimp only
  let Active := {i : I // (∑ j, (A i j : ℝ) * x j) = (b i : ℝ)}
  let _ : Fintype Active := Fintype.ofFinite Active
  let row : I → J → ℝ := fun i j => A i j
  let C := generatedProperCone (fun i : Active => row i.1)
  have hc : c ∈ C := by
    by_contra hn
    obtain ⟨f, hf, hneg⟩ := C.hyperplane_separation_point hn
    let d : J → ℝ := fun j => -f (Pi.single j 1)
    have hdir (a : J → ℝ) : dot a d = -f a := by
      rw [coordinate_dual_eval]
      simp [dot, d, mul_neg, Finset.sum_neg_distrib]
    have hnrow (i : Active) : row i.1 ∈ C := by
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
    have hevent : ∀ᶠ n in atTop, y n ∈ rationalPolyhedron A b := by
      change ∀ᶠ n in atTop, ∀ i, dot (row i) (y n) ≤ (b i : ℝ)
      rw [eventually_all]
      intro i
      by_cases hi : dot (row i) x = (b i : ℝ)
      · have hfac : dot (row i) d ≤ 0 := by
          rw [hdir]
          exact neg_nonpos.mpr (hf _ (hnrow ⟨i, hi⟩))
        exact Eventually.of_forall fun n => by
          rw [hrow, hi]
          have := mul_nonpos_of_nonneg_of_nonpos (step_pos n).le hfac
          linarith
      · have ht : Tendsto (fun n => dot (row i) (y n)) atTop (𝓝 (dot (row i) x)) :=
          tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (tendsto_pi_nhds.mp hy j)
        exact (ht.eventually_lt tendsto_const_nhds (lt_of_le_of_ne (hx i) hi)).mono fun _ hn => hn.le
    obtain ⟨n, hy⟩ := hevent.exists
    have hm : dot c (y n) ≤ dot c x := hmax hy
    rw [hrow, hdir] at hm
    have hpos := mul_pos (step_pos n) (neg_pos.mpr hneg)
    linarith
  obtain ⟨w, hw, he⟩ := hc
  refine ⟨w, hw, fun j => ?_⟩
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row] using congrFun he j

/-- Real active-face multipliers can be chosen rational for rational data.
They reproduce the primal maximum exactly by complementary slackness. -/
theorem exists_rational_active_dual
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ) {x : J → ℝ}
    (hx : x ∈ rationalPolyhedron A b)
    (hmax : IsMaxOn (fun v => dot (fun j => (c j : ℝ)) v) (rationalPolyhedron A b) x) :
    let Active := {i : I // (∑ j, (A i j : ℝ) * x j) = (b i : ℝ)}
    letI : Fintype Active := Fintype.ofFinite Active
    ∃ (w : Active → ℚ), (∀ i, 0 ≤ w i) ∧ (∀ j, ∑ i, w i * A i.1 j = c j) ∧
      ((∑ i, w i * b i.1 : ℚ) : ℝ) = dot (fun j => (c j : ℝ)) x := by
  classical
  dsimp only
  let Active := {i : I // (∑ j, (A i j : ℝ) * x j) = (b i : ℝ)}
  let _ : Fintype Active := Fintype.ofFinite Active
  obtain ⟨w, hw, hcomp⟩ := exists_nonnegative_active_dual A b (fun j => (c j : ℝ)) hx hmax
  let M : Active ⊕ (J × Bool) → Active → ℚ
    | .inl i, k => if k = i then -1 else 0
    | .inr (j, false), k => A k.1 j
    | .inr (j, true), k => -A k.1 j
  let d : Active ⊕ (J × Bool) → ℚ
    | .inl _ => 0
    | .inr (j, false) => c j
    | .inr (j, true) => -c j
  have hh (i : Active) : (∑ k, (M (.inl i) k : ℝ) * w k) ≤ (d (.inl i) : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simpa [M, d] using neg_nonpos.mpr (hw i)
    · intro k _ hki
      simp [M, hki]
    · simp
  have he (j : J) : (∑ i, (A i.1 j : ℝ) * w i) = (c j : ℝ) := by
    simpa only [mul_comm] using hcomp j
  have ha (r : Active ⊕ (J × Bool)) : (∑ i, (M r i : ℝ) * w i) ≤ (d r : ℝ) := by
    rcases r with i | ⟨j, f⟩
    · exact hh i
    · cases f
      · exact (he j).le
      · simpa [M, d, neg_mul, Finset.sum_neg_distrib] using (he j).ge
  obtain ⟨z, hz, _⟩ := exists_rat_seq_same_affine_face M d w ha
  have hn (i : Active) : 0 ≤ z 0 i := by
    have hh := (hz 0 (.inl i)).1
    rw [Finset.sum_eq_single i] at hh
    · simpa [M, d] using hh
    · intro k _ hki
      simp [M, hki]
    · simp
  have hmatch (j : J) : ∑ i, z 0 i * A i.1 j = c j := by
    apply le_antisymm
    · simpa only [M, d, mul_comm] using (hz 0 (.inr (j, false))).1
    · simpa [M, d, mul_comm, neg_mul, Finset.sum_neg_distrib] using (hz 0 (.inr (j, true))).1
  refine ⟨z 0, hn, hmatch, ?_⟩
  have hj (j : J) : (∑ i, (z 0 i : ℝ) * (A i.1 j : ℝ)) = (c j : ℝ) := by
    exact_mod_cast hmatch j
  unfold dot
  push_cast
  calc
    (∑ i, (z 0 i : ℝ) * (b i.1 : ℝ)) =
        ∑ i, ∑ j, ((z 0 i : ℝ) * (A i.1 j : ℝ)) * x j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← i.property, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.sum_mul, hj]

end DufetelleMath.Optimization
