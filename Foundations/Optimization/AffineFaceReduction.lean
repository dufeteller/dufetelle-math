/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Card

/-!
# Reduction of faces for strict affine constraints

A system of affine implications aᵢ > 0 ⇒ bᵢ > 0 on a convex region is
reduced by restricting to aᵢ = 0 whenever bᵢ is identically zero.
Once every remaining bᵢ can be positive, the feasible strict points
are dense in the reduced region.
-/

open Set
open scoped Topology

namespace DufetelleMath.Optimization

variable {E K : Type*} [AddCommGroup E] [Module ℝ E]

/-- Points satisfying the active strict implications. -/
def StrictAffineFeasible (a b : K → E →ᵃ[ℝ] ℝ) (P : Set E) (active : Finset K) : Set E :=
  {x ∈ P | ∀ k ∈ active, 0 < a k x → 0 < b k x}

variable [DecidableEq K] {a b : K → E →ᵃ[ℝ] ℝ}

omit [DecidableEq K] in
theorem strictAffineFeasible_subset (P : Set E) (active : Finset K) :
    StrictAffineFeasible a b P active ⊆ P := fun _ hx => hx.1

theorem strictAffineFeasible_drop {P : Set E} {active : Finset K} {k : K}
    (hk : k ∈ active) (ha : ∀ x ∈ P, 0 ≤ a k x) (hb : ∀ x ∈ P, b k x = 0) :
    StrictAffineFeasible a b P active =
      StrictAffineFeasible a b (P ∩ (a k) ⁻¹' {0}) (active.erase k) := by
  ext x
  constructor
  · intro hx
    refine ⟨⟨hx.1, le_antisymm ?_ (ha x hx.1)⟩, fun j hj => hx.2 j (Finset.mem_of_mem_erase hj)⟩
    exact le_of_not_gt fun hpos => (lt_irrefl (0 : ℝ)) ((hb x hx.1) ▸ hx.2 k hk hpos)
  · intro hx
    refine ⟨hx.1.1, ?_⟩
    intro j hj hpos
    by_cases hjk : j = k
    · subst j
      exact False.elim ((lt_irrefl (0 : ℝ)) ((show a k x = 0 from hx.1.2) ▸ hpos))
    · exact hx.2 j (Finset.mem_erase.mpr ⟨hjk, hj⟩) hpos

private theorem affine_positive_lineMap {f : E →ᵃ[ℝ] ℝ} {x y : E} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hx : 0 ≤ f x) (hy : 0 ≤ f y)
    (hpos : 0 < f x ∨ 0 < f y) :
    0 < f (AffineMap.lineMap x y t) := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  simp only [smul_eq_mul]
  have ht' : 0 < 1 - t := sub_pos.mpr ht.2
  rcases hpos with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos ht' h) (mul_nonneg ht.1.le hy)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht'.le hx) (mul_pos ht.1 h)

theorem exists_strictAffine_anchor {P : Set E} {active : Finset K}
    (hne : P.Nonempty) (hconv : Convex ℝ P) (hb : ∀ k ∈ active, ∀ x ∈ P, 0 ≤ b k x)
    (hw : ∀ k ∈ active, ∃ x ∈ P, 0 < b k x) :
    ∃ x ∈ P, ∀ k ∈ active, 0 < b k x := by
  induction active using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, by simp⟩
  | insert j indices hj ih =>
    obtain ⟨x, hx, hpos⟩ := ih
      (fun k hk => hb k (Finset.mem_insert_of_mem hk))
      (fun k hk => hw k (Finset.mem_insert_of_mem hk))
    obtain ⟨y, hy, hjpos⟩ := hw j (Finset.mem_insert_self _ _)
    have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    refine ⟨_, hconv.lineMap_mem hx hy ⟨ht.1.le, ht.2.le⟩, ?_⟩
    intro k hk
    refine affine_positive_lineMap ht (hb k hk x hx) (hb k hk y hy) ?_
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Or.inr hjpos
    · exact Or.inl (hpos k hk')

section Topology

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

omit [DecidableEq K] in
theorem closure_strictAffineFeasible_of_anchor {P : Set E} {active : Finset K}
    (hclosed : IsClosed P) (hconv : Convex ℝ P) (hb : ∀ k ∈ active, ∀ x ∈ P, 0 ≤ b k x)
    {anchor : E} (hanchor : anchor ∈ P) (hpos : ∀ k ∈ active, 0 < b k anchor) :
    closure (StrictAffineFeasible a b P active) = P := by
  apply Subset.antisymm (closure_minimal (strictAffineFeasible_subset _ _) hclosed)
  intro x hx
  have hseg : openSegment ℝ x anchor ⊆ StrictAffineFeasible a b P active := by
    intro z hz
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    refine ⟨hconv.lineMap_mem hx hanchor ⟨ht.1.le, ht.2.le⟩, fun k hk _ => ?_⟩
    exact affine_positive_lineMap ht (hb k hk x hx) (hpos k hk).le (Or.inr (hpos k hk))
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ x anchor))

/-- Once every remaining consequent can be positive, the reduced region is the exact closure. -/
theorem closure_strictAffineFeasible {P : Set E} {active : Finset K}
    (hclosed : IsClosed P) (hconv : Convex ℝ P) (hb : ∀ k ∈ active, ∀ x ∈ P, 0 ≤ b k x)
    (hw : ∀ k ∈ active, ∃ x ∈ P, 0 < b k x) :
    closure (StrictAffineFeasible a b P active) = P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp [StrictAffineFeasible]
  · obtain ⟨anchor, ha, hp⟩ := exists_strictAffine_anchor hne hconv hb hw
    exact closure_strictAffineFeasible_of_anchor hclosed hconv hb ha hp

/-- Repeated forced-zero reductions terminate within the number of implications.
The final region is the closure of the original physical feasible set. -/
theorem reduce_strictAffineFeasible {P : Set E} {active : Finset K}
    (hcontinuous : ∀ k, Continuous (a k))
    (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (ha : ∀ k ∈ active, ∀ x ∈ P, 0 ≤ a k x) (hb : ∀ k ∈ active, ∀ x ∈ P, 0 ≤ b k x) :
    ∃ Q ⊆ P, ∃ remaining ⊆ active, IsClosed Q ∧ Convex ℝ Q ∧
      StrictAffineFeasible a b P active = StrictAffineFeasible a b Q remaining ∧
      (∀ k ∈ remaining, ∃ x ∈ Q, 0 < b k x) ∧
      closure (StrictAffineFeasible a b P active) = Q := by
  classical
  by_cases hw : ∀ k ∈ active, ∃ x ∈ P, 0 < b k x
  · exact ⟨P, Subset.rfl, active, Finset.Subset.rfl, hclosed, hconv, rfl, hw,
      closure_strictAffineFeasible hclosed hconv hb hw⟩
  · obtain ⟨k, hk⟩ := not_forall.mp hw
    have hkactive : k ∈ active := by
      by_contra hn
      exact hk (fun hm => (hn hm).elim)
    have hzero (x : E) (hx : x ∈ P) : b k x ≤ 0 :=
      le_of_not_gt fun hpos => hk (fun _ => ⟨x, hx, hpos⟩)
    let Q := P ∩ (a k) ⁻¹' {0}
    have hQ : IsClosed Q := hclosed.inter (isClosed_singleton.preimage (hcontinuous k))
    have hQconv : Convex ℝ Q := hconv.inter ((convex_singleton (𝕜 := ℝ) (0 : ℝ)).affine_preimage (a k))
    have hphysical : StrictAffineFeasible a b P active =
        StrictAffineFeasible a b Q (active.erase k) :=
      strictAffineFeasible_drop hkactive (ha k hkactive)
        (fun x hx => le_antisymm (hzero x hx) (hb k hkactive x hx))
    obtain ⟨F, hFQ, rest, hr, hcF, hvF, hsame, hdone, hclosure⟩ := reduce_strictAffineFeasible
      hcontinuous hQ hQconv
      (fun i hi x hx => ha i (Finset.mem_of_mem_erase hi) x hx.1)
      (fun i hi x hx => hb i (Finset.mem_of_mem_erase hi) x hx.1)
    exact ⟨F, hFQ.trans inter_subset_left, rest, hr.trans (Finset.erase_subset _ _),
      hcF, hvF, hphysical.trans hsame, hdone, hphysical ▸ hclosure⟩
termination_by active.card
decreasing_by exact Finset.card_erase_lt_of_mem hkactive

omit [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- A continuous objective attains its maximum on the compact reduced region,
and this value is the supremum over the original strict points. -/
theorem exists_isMaxOn_isLUB_of_closure_eq {S Q : Set E} {f : E → ℝ}
    (hclosure : closure S = Q) (hcompact : IsCompact Q) (hne : Q.Nonempty) (hf : Continuous f) :
    ∃ x ∈ Q, IsMaxOn f Q x ∧ IsLUB (f '' S) (f x) := by
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn hne hf.continuousOn
  have hsub : S ⊆ Q := hclosure ▸ subset_closure
  refine ⟨x, hx, hmax, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hmax (hsub hy)
  · intro u hu
    by_contra! hlt
    have hneigh : f ⁻¹' Ioi u ∈ 𝓝 x :=
      (isOpen_Ioi.preimage hf).mem_nhds hlt
    have hxcl : x ∈ closure S := hclosure.symm ▸ hx
    obtain ⟨v, hfv, hv⟩ := mem_closure_iff_nhds.mp hxcl _ hneigh
    exact (not_lt_of_ge (hu (mem_image_of_mem f hv))) hfv

end Topology

end DufetelleMath.Optimization
