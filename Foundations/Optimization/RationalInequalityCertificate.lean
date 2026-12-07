import Foundations.Optimization.RationalPolyhedronDual

/-! Executable exact certificates for a program in inequality form. -/

open Set
open scoped BigOperators

namespace DufetelleMath.Optimization.RationalInequalityCertificate

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The nonnegative dual is for the inequality presentation `A x ≤ b`.
Every sign constraint of the primal also appears as a row of `A`. -/
def verifyDual (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ) (y : I → ℚ) (bound : ℚ) : Bool :=
  decide ((∀ i, 0 ≤ y i) ∧ (∀ j, transposeMultiply A y j = c j) ∧ dot y b ≤ bound)

/-- Test primal feasibility and verify a dual bound at exactly the claimed primal value. -/
def verifyOptimum (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ) (x : J → ℚ) (y : I → ℚ) : Bool :=
  decide (∀ i, multiply A x i ≤ b i) && verifyDual A b c y (dot c x)

/-- A rational certificate bounds the objective on the entire real polyhedron. -/
theorem verifyDual_sound_real (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    {y : I → ℚ} {bound : ℚ} (h : verifyDual A b c y bound = true)
    {x : J → ℝ} (hx : x ∈ rationalPolyhedron A b) : dot (fun j => (c j : ℝ)) x ≤ (bound : ℝ) := by
  have hv : (∀ i, 0 ≤ y i) ∧ (∀ j, transposeMultiply A y j = c j) ∧ dot y b ≤ bound :=
    of_decide_eq_true h
  let AR (i : I) (j : J) : ℝ := A i j
  let yR (i : I) : ℝ := y i
  have he (j : J) : transposeMultiply AR yR j = (c j : ℝ) := by
    have hj := hv.2.1 j
    unfold transposeMultiply at hj
    change (∑ i, (A i j : ℝ) * (y i : ℝ)) = (c j : ℝ)
    exact_mod_cast hj
  calc
    dot (fun j => (c j : ℝ)) x = dot (transposeMultiply AR yR) x := by
      congr 1
      exact funext fun j => (he j).symm
    _ = dot yR (multiply AR x) := by rw [← dot_transposeMultiply]
    _ ≤ dot yR (fun i => (b i : ℝ)) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hx i) (Rat.cast_nonneg.mpr (hv.1 i))
    _ ≤ (bound : ℝ) := by
      change (∑ i, (y i : ℝ) * (b i : ℝ)) ≤ (bound : ℝ)
      have hb := hv.2.2
      unfold dot at hb
      exact_mod_cast hb

/-- An accepted primal-dual pair certifies a real maximum, despite the input
and the tests using exact rational arithmetic only. -/
theorem verifyOptimum_sound_real (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    {x : J → ℚ} {y : I → ℚ} (h : verifyOptimum A b c x y = true) :
    (fun j => (x j : ℝ)) ∈ rationalPolyhedron A b ∧
      IsMaxOn (dot (fun j => (c j : ℝ))) (rationalPolyhedron A b) (fun j => (x j : ℝ)) := by
  obtain ⟨hp, hd⟩ := Bool.and_eq_true_iff.mp h
  have hp' : ∀ i, multiply A x i ≤ b i := of_decide_eq_true hp
  refine ⟨fun i => ?_, fun z hz => ?_⟩
  · change (∑ j, (A i j : ℝ) * (x j : ℝ)) ≤ (b i : ℝ)
    have hi := hp' i
    unfold multiply dot at hi
    exact_mod_cast hi
  · have hb := verifyDual_sound_real A b c hd hz
    change dot (fun j => (c j : ℝ)) z ≤ dot (fun j => (c j : ℝ)) (fun j => (x j : ℝ))
    convert hb using 1
    simp [dot]

/-- The active dual can be extended by zeros to all constraint rows, producing
an accepted exact certificate from any rational maximizer. -/
theorem exists_verified_dual (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ) {x : J → ℚ}
    (hx : (fun j => (x j : ℝ)) ∈ rationalPolyhedron A b)
    (hm : IsMaxOn (dot (fun j => (c j : ℝ))) (rationalPolyhedron A b) (fun j => (x j : ℝ))) :
    ∃ y : I → ℚ, verifyOptimum A b c x y = true := by
  classical
  obtain ⟨w, hw, hcomp, hcost⟩ := exists_rational_active_dual A b c hx hm
  let active (i : I) := (∑ j, (A i j : ℝ) * (x j : ℝ)) = (b i : ℝ)
  let _ : Fintype {i // active i} := Fintype.ofFinite {i // active i}
  let y (i : I) := if hi : active i then w ⟨i, hi⟩ else 0
  have hnon (i : I) : 0 ≤ y i := by
    by_cases h : active i
    · simpa [y, h] using hw ⟨i, h⟩
    · simp [y, h]
  have hsum (f : I → ℚ) : ∑ i, y i * f i = ∑ i : {i // active i}, w i * f i.1 := by
    symm
    calc
      _ = ∑ i ∈ Finset.univ.filter active, y i * f i := by
        apply Finset.sum_bij (fun i _ => i.1)
        · intro i _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
        · intro i _ j _ hh
          exact Subtype.ext hh
        · intro i hi
          exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
        · intro i _
          simp [y, i.property]
      _ = ∑ i, y i * f i := Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
        have hni : ¬active i := by simpa using hi
        simp [y, hni]
  have hvalue : dot y b = dot c x := by
    change ((∑ i : {i // active i}, w i * b i.1 : ℚ) : ℝ) =
      dot (fun j => (c j : ℝ)) (fun j => (x j : ℝ)) at hcost
    rw [← hsum b] at hcost
    change ((∑ i, y i * b i : ℚ) : ℝ) = ∑ j, (c j : ℝ) * (x j : ℝ) at hcost
    unfold dot
    exact_mod_cast hcost
  refine ⟨y, Bool.and_eq_true_iff.mpr ⟨decide_eq_true fun i => ?_, decide_eq_true ?_⟩⟩
  · have hi := hx i
    change (∑ j, (A i j : ℝ) * (x j : ℝ)) ≤ (b i : ℝ) at hi
    unfold multiply dot
    exact_mod_cast hi
  · refine ⟨hnon, fun j => ?_, hvalue.le⟩
    simp only [transposeMultiply, mul_comm (A _ j) (y _), hsum (fun i => A i j)]
    exact hcomp j

end DufetelleMath.Optimization.RationalInequalityCertificate
