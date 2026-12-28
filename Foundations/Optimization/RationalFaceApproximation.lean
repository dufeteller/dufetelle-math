/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Optimization.RationalPolyhedronDensity
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Foundations.Optimization.AffineFaceReduction

/-! Rational witnesses for strict affine implications on polyhedra. -/

open Filter Set
open scoped BigOperators Topology

namespace DufetelleMath.Optimization

/-- Rational coefficients of an affine form on a finite-dimensional coordinate space. -/
structure RationalAffineForm (J : Type*) where
  coefficient : J → ℚ
  constant : ℚ

namespace RationalAffineForm

variable {J : Type*} [Fintype J]

private def linear (f : RationalAffineForm J) : (J → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, (f.coefficient j : ℝ) * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The affine form, interpreted over the real coordinates. -/
def toReal (f : RationalAffineForm J) : (J → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := f.linear x + f.constant
  linear := f.linear
  map_vadd' v x := by
    rw [vadd_eq_add, map_add]
    simp [vadd_eq_add, add_assoc]

theorem continuous_toReal (f : RationalAffineForm J) : Continuous f.toReal := by
  change Continuous (fun x : J → ℝ => (∑ j, (f.coefficient j : ℝ) * x j) + f.constant)
  exact (continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))).add continuous_const

theorem nonnegative_iff (f : RationalAffineForm J) (x : J → ℝ) :
    0 ≤ f.toReal x ↔ (∑ j, ((-(f.coefficient j) : ℚ) : ℝ) * x j) ≤ (f.constant : ℝ) := by
  change 0 ≤ (∑ j, (f.coefficient j : ℝ) * x j) + (f.constant : ℝ) ↔ _
  simp only [Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  constructor <;> intro hx <;> linarith

theorem zero_iff (f : RationalAffineForm J) (x : J → ℝ) :
    f.toReal x = 0 ↔ (∑ j, ((-(f.coefficient j) : ℚ) : ℝ) * x j) = (f.constant : ℝ) := by
  change (∑ j, (f.coefficient j : ℝ) * x j) + (f.constant : ℝ) = 0 ↔ _
  simp only [Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  constructor <;> intro hx <;> linarith

end RationalAffineForm

variable {I J K : Type*} [Finite I] [Fintype J]

/-- A polyhedron defined by finitely many rational inequalities. -/
def rationalPolyhedron (A : I → J → ℚ) (b : I → ℚ) : Set (J → ℝ) :=
  {x | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)}

omit [Finite I] in
theorem isClosed_rationalPolyhedron (A : I → J → ℚ) (b : I → ℚ) :
    IsClosed (rationalPolyhedron A b) := by
  classical
  have he : rationalPolyhedron A b =
      ⋂ i, {x : J → ℝ | ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)} := by
    ext x
    simp [rationalPolyhedron]
  rw [he]
  exact isClosed_iInter fun i =>
    isClosed_le (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
      continuous_const

omit [Finite I] in
theorem convex_rationalPolyhedron (A : I → J → ℚ) (b : I → ℚ) :
    Convex ℝ (rationalPolyhedron A b) := by
  intro x hx y hy a b' ha hb' hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have hr (c : ℝ) (u : J → ℝ) :
      ∑ j, (A i j : ℝ) * (c * u j) = c * ∑ j, (A i j : ℝ) * u j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hr a x, hr b' y]
  calc
    _ ≤ a * (b i : ℝ) + b' * (b i : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb')
    _ = _ := by rw [← add_mul, hab, one_mul]

/-- Preserve all the positivity implications, including those lying on exact faces. -/
theorem exists_rat_seq_strictAffineFeasible
    (A : I → J → ℚ) (bound : I → ℚ) (a b : K → RationalAffineForm J) (active : Finset K)
    (ha : ∀ k ∈ active, ∀ x ∈ rationalPolyhedron A bound, 0 ≤ (a k).toReal x)
    (hb : ∀ k ∈ active, ∀ x ∈ rationalPolyhedron A bound, 0 ≤ (b k).toReal x)
    {x : J → ℝ}
    (hx : x ∈ StrictAffineFeasible (fun k => (a k).toReal) (fun k => (b k).toReal)
      (rationalPolyhedron A bound) active) :
    ∃ z : ℕ → J → ℚ,
      (∀ n, (fun j => (z n j : ℝ)) ∈ StrictAffineFeasible (fun k => (a k).toReal)
        (fun k => (b k).toReal) (rationalPolyhedron A bound) active) ∧
      Tendsto (fun n j => (z n j : ℝ)) atTop (𝓝 x) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let extra : active × Bool → RationalAffineForm J := fun (k, side) => if side then b k else a k
  let C : I ⊕ (active × Bool) → J → ℚ := Sum.elim A (fun k j => -(extra k).coefficient j)
  let d : I ⊕ (active × Bool) → ℚ := Sum.elim bound (fun k => (extra k).constant)
  have hc : ∀ i, (∑ j, (C i j : ℝ) * x j) ≤ (d i : ℝ) := by
    rintro (i | ⟨k, side⟩)
    · exact hx.1 i
    · have hpos : 0 ≤ (extra (k, side)).toReal x := by
        cases side
        · exact ha k k.property x hx.1
        · exact hb k k.property x hx.1
      exact ((extra (k, side)).nonnegative_iff x).mp hpos
  obtain ⟨z, hz, ht⟩ := exists_rat_seq_same_affine_face C d x hc
  refine ⟨z, fun n => ⟨fun i => ?_, fun k hk hpos => ?_⟩, ht⟩
  · have hh : (∑ j, A i j * z n j) ≤ bound i := (hz n (.inl i)).1
    change (∑ j, (A i j : ℝ) * (z n j : ℝ)) ≤ (bound i : ℝ)
    exact_mod_cast hh
  · let v : J → ℝ := fun j => z n j
    have hz0 (side : Bool) : (extra (⟨k, hk⟩, side)).toReal v = 0 ↔
        (extra (⟨k, hk⟩, side)).toReal x = 0 := by
      simp only [RationalAffineForm.zero_iff]
      let row : I ⊕ (active × Bool) := .inr (⟨k, hk⟩, side)
      change ((∑ j, (C row j : ℝ) * (z n j : ℝ)) = (d row : ℝ)) ↔
        ((∑ j, (C row j : ℝ) * x j) = (d row : ℝ))
      have h := (hz n row).2
      constructor
      · intro hv
        apply h.mp
        exact_mod_cast hv
      · intro hx
        have hv := h.mpr hx
        exact_mod_cast hv
    have hne : (a k).toReal x ≠ 0 := fun h =>
      (ne_of_gt hpos) ((hz0 false).mpr h)
    have hbx := hx.2 k hk (lt_of_le_of_ne (ha k hk x hx.1) hne.symm)
    have hbv : 0 ≤ (b k).toReal v := by
      apply ((b k).nonnegative_iff v).mpr
      let row : I ⊕ (active × Bool) := .inr (⟨k, hk⟩, true)
      change (∑ j, (C row j : ℝ) * (z n j : ℝ)) ≤ (d row : ℝ)
      have hh := (hz n row).1
      exact_mod_cast hh
    exact lt_of_le_of_ne hbv fun he => (ne_of_gt hbx) ((hz0 true).mp he.symm)

/-- Real coordinate vectors admitting a rational representative in the specified set. -/
def rationalPoints (S : Set (J → ℝ)) : Set (J → ℝ) :=
  (fun z : J → ℚ => fun j => (z j : ℝ)) '' {z | (fun j => (z j : ℝ)) ∈ S}

/-- Every physically feasible point is in the closure of the rational physical points. -/
theorem closure_rationalPoints_strictAffineFeasible
    (A : I → J → ℚ) (bound : I → ℚ) (a b : K → RationalAffineForm J) (active : Finset K)
    (ha : ∀ k ∈ active, ∀ x ∈ rationalPolyhedron A bound, 0 ≤ (a k).toReal x)
    (hb : ∀ k ∈ active, ∀ x ∈ rationalPolyhedron A bound, 0 ≤ (b k).toReal x) :
    let S := StrictAffineFeasible (fun k => (a k).toReal) (fun k => (b k).toReal)
      (rationalPolyhedron A bound) active
    closure (rationalPoints S) = closure S := by
  dsimp only
  apply Subset.antisymm
  · exact closure_mono fun _ ⟨z, hz, he⟩ => he ▸ hz
  · apply closure_minimal _ isClosed_closure
    intro x hx
    obtain ⟨z, hz, ht⟩ := exists_rat_seq_strictAffineFeasible A bound a b active ha hb hx
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨z n, hz n, rfl⟩)

/-- V13 Lemma 56.2 with rational approximation of the physical supremum.
For a nonempty reduced face, the relaxed optimal value is the supremum of
physical rational values. The objective can be any continuous function. -/
theorem reduce_rationalPolyhedron_strictFaces [DecidableEq K]
    (A : I → J → ℚ) (bound : I → ℚ) (a b : K → RationalAffineForm J) (active : Finset K)
    (hcompact : IsCompact (rationalPolyhedron A bound))
    (ha : ∀ k ∈ active, ∀ x ∈ rationalPolyhedron A bound, 0 ≤ (a k).toReal x)
    (hb : ∀ k ∈ active, ∀ x ∈ rationalPolyhedron A bound, 0 ≤ (b k).toReal x)
    (objective : (J → ℝ) → ℝ) (hf : Continuous objective) :
    let S := StrictAffineFeasible (fun k => (a k).toReal) (fun k => (b k).toReal)
      (rationalPolyhedron A bound) active
    ∃ Q ⊆ rationalPolyhedron A bound, ∃ remaining ⊆ active,
      IsCompact Q ∧ Convex ℝ Q ∧
      S = StrictAffineFeasible (fun k => (a k).toReal) (fun k => (b k).toReal) Q remaining ∧
      (∀ k ∈ remaining, ∃ x ∈ Q, 0 < (b k).toReal x) ∧
      closure S = Q ∧ closure (rationalPoints S) = Q ∧
      (Q.Nonempty → ∃ x ∈ Q, IsMaxOn objective Q x ∧ IsLUB (objective '' S) (objective x) ∧
        ∀ ε > 0, ∃ z : J → ℚ, (fun j => (z j : ℝ)) ∈ S ∧
          objective x - ε < objective (fun j => (z j : ℝ))) := by
  dsimp only
  obtain ⟨Q, hsub, rem, hrem, hclosed, hconv, hsame, hpos, hcl⟩ :=
    reduce_strictAffineFeasible (fun k => (a k).continuous_toReal)
      (isClosed_rationalPolyhedron A bound) (convex_rationalPolyhedron A bound) ha hb
  have hc : IsCompact Q := hcompact.of_isClosed_subset hclosed hsub
  have hclrat := (closure_rationalPoints_strictAffineFeasible A bound a b active ha hb).trans hcl
  refine ⟨Q, hsub, rem, hrem, hc, hconv, hsame, hpos, hcl, hclrat, fun hn => ?_⟩
  obtain ⟨x, hx, hmax, hlub⟩ := exists_isMaxOn_isLUB_of_closure_eq hcl hc hn hf
  obtain ⟨y, hy, hymax, hrat⟩ := exists_isMaxOn_isLUB_of_closure_eq hclrat hc hn hf
  have hval : objective x = objective y :=
    le_antisymm (hymax hx) (hmax hy)
  refine ⟨x, hx, hmax, hlub, fun ε he => ?_⟩
  by_contra! hfail
  have hcontra := hrat.2 (show objective x - ε ∈ upperBounds (objective '' rationalPoints _) from by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hfail z hz)
  linarith

end DufetelleMath.Optimization
