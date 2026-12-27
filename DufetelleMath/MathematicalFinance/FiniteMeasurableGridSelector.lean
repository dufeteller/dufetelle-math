/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Nat.Find

/-! Measurable deterministic selection from a finite strike grid. -/

open Set MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Accept the first available index in a finite family of measurable
cells. A default is used only when all cells fail. -/
theorem exists_measurable_first_gridCell {X : Type*} [MeasurableSpace X] {n : ℕ}
    (default : Fin n) (cell : Fin n → Set X) (hcell : ∀ i, MeasurableSet (cell i)) :
    ∃ select : X → Fin n, (∀ i, MeasurableSet {x | select x = i}) ∧
      ∀ x, (∃ i, x ∈ cell i) → x ∈ cell (select x) := by
  classical
  let pred (x : X) (i : ℕ) : Prop := ∃ h : i < n, x ∈ cell ⟨i,h⟩
  have hGood (x : X) : (∃ i, pred x i) ↔ ∃ j, x ∈ cell j :=
    ⟨fun ⟨i,hi,hx⟩ => ⟨⟨i,hi⟩,hx⟩,fun ⟨j,hj⟩ => ⟨j,j.isLt,hj⟩⟩
  let select (x : X) : Fin n := if h : ∃ i, pred x i then ⟨Nat.find h,(Nat.find_spec h).choose⟩ else default
  refine ⟨select,?_,?_⟩
  · intro j
    have e : {x | select x = j} =
        (cell j ∩ ⋂ i : Fin n, if i < j then (cell i)ᶜ else univ) ∪
          (if default = j then (⋃ i : Fin n, cell i)ᶜ else ∅) := by
      ext x
      simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_iInter]
      by_cases h : ∃ i, pred x i
      · have hnot : x ∉ (if default = j then (⋃ i : Fin n, cell i)ᶜ else ∅) := by
          split
          · simpa only [mem_compl_iff,mem_iUnion,not_not] using (hGood x).1 h
          · simp
        rw [or_iff_left hnot]
        change (if h' : ∃ i, pred x i then ⟨Nat.find h',(Nat.find_spec h').choose⟩ else default) = j ↔ _
        rw [dite_eq_left h]
        constructor
        · intro e
          have he : Nat.find h = j := congrArg Fin.val e
          have hmem : x ∈ cell (⟨Nat.find h,(Nat.find_spec h).choose⟩ : Fin n) := (Nat.find_spec h).choose_spec
          refine ⟨e ▸ hmem,?_⟩
          · intro i
            by_cases hi : i < j
            · simpa only [ite_eq_left hi,mem_compl_iff] using
                (fun hx : x ∈ cell i => (Nat.find_min h (show (i : ℕ) < Nat.find h by rw [he]; exact hi)) ⟨i.isLt,hx⟩)
            · simp [ite_eq_right hi]
        · rintro ⟨hj,hmin⟩
          apply Fin.ext
          apply (Nat.find_eq_iff h).mpr
          refine ⟨⟨j.isLt,hj⟩,?_⟩
          intro i hi hx
          obtain ⟨h0,hx⟩ := hx
          have hix : (⟨i,h0⟩ : Fin n) < j := hi
          have hn : x ∉ cell ⟨i,h0⟩ := by simpa only [ite_eq_left hix,mem_compl_iff] using hmin ⟨i,h0⟩
          exact hn hx
      · have hj : x ∉ cell j := fun hx => h ⟨j,j.isLt,hx⟩
        have hnone : x ∉ ⋃ i : Fin n, cell i := fun hx => h ((hGood x).2 (mem_iUnion.mp hx))
        simp [select,dite_eq_right h,hj,show ∀ i, x ∉ cell i from fun i hi => h ⟨i,i.isLt,hi⟩]
    rw [e]
    refine ((hcell j).inter (MeasurableSet.iInter fun i => ?_)).union ?_
    · split
      · exact (hcell i).compl
      · exact MeasurableSet.univ
    · split
      · exact (MeasurableSet.iUnion hcell).compl
      · exact MeasurableSet.empty
  · intro x hx
    have h := (hGood x).2 hx
    change x ∈ cell (if h : ∃ i, pred x i then ⟨Nat.find h,(Nat.find_spec h).choose⟩ else default)
    rw [dite_eq_left h]
    exact (Nat.find_spec h).choose_spec

end DufetelleMath.MathematicalFinance
