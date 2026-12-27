/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.TransitionEvent
import Foundations.MeasureTheory.AppendTransition

/-! Probability laws on each finite observation grid with unrestricted intermediate dates. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]

variable (Q : ι → Measure E) (K : ι → ι → Kernel E E)

/-- On a finite grid, observations strictly before the terminal date restrict its law
according to the selected transitions. Grid dates not selected for observation are free. -/
def RealizesGridEvents (I : Finset ι) (P : Measure (ι → E)) : Prop :=
  ∀ (J : Finset ι), J ⊆ I → ∀ t ∈ I, (∀ j ∈ J, j < t) →
    ∀ B : ι → Set E, (∀ i, MeasurableSet (B i)) →
      (P.restrict {ω | ∀ j ∈ J, ω j ∈ B j}).map (fun ω => ω t) =
        transitionEvent Q K B J t

variable {Q K}

theorem restrict_grid_last (P : Measure (ι → E)) (J : Finset ι) (s : ι)
    (B : ι → Set E) (hB : MeasurableSet (B s)) :
    (P.restrict {ω | ∀ j ∈ insert s J, ω j ∈ B j}).map (fun ω => ω s) =
      ((P.restrict {ω | ∀ j ∈ J, ω j ∈ B j}).map (fun ω => ω s)).restrict (B s) := by
  rw [Measure.restrict_map (measurable_pi_apply s) hB,
    Measure.restrict_restrict ((measurable_pi_apply s) hB)]
  congr 2
  ext ω
  simp

private theorem RealizesGridEvents.next {P : Measure (ι → E)} {I : Finset ι}
    (h : RealizesGridEvents Q K I P) (hc : IsConsistentTransitionFamily Q K)
    {s t : ι} (hs : s ∈ I) (hm : ∀ i ∈ I, i ≤ s) (hst : s < t)
    {J : Finset ι} (hJ : J ⊆ I) (B : ι → Set E) (hB : ∀ i, MeasurableSet (B i)) :
    K s t ∘ₘ (P.restrict {ω | ∀ j ∈ J, ω j ∈ B j}).map (fun ω => ω s) =
      transitionEvent Q K B J t := by
  by_cases hj : s ∈ J
  · have hl (j : ι) (h : j ∈ J.erase s) : j < s :=
      lt_of_le_of_ne (hm _ (hJ (Finset.mem_of_mem_erase h))) (Finset.ne_of_mem_erase h)
    have h₀ := h (J.erase s) ((Finset.erase_subset _ _).trans hJ) s hs hl B hB
    have he := restrict_grid_last P (J.erase s) s B (hB s)
    rw [Finset.insert_erase hj,h₀] at he
    rw [he]
    exact ((congrArg (fun A => transitionEvent Q K B A t) (Finset.insert_erase hj).symm).trans
      (transitionEvent_insert Q K B hl t)).symm
  have hl (j : ι) (h : j ∈ J) : j < s := lt_of_le_of_ne (hm _ (hJ h)) (fun e => hj (e ▸ h))
  rw [h J hJ s hs hl B hB]
  exact hc.event_comp B J hl hst.le

private theorem probability_singleton_grid (Q : ι → Measure E) [∀ t, IsProbabilityMeasure (Q t)]
    (K : ι → ι → Kernel E E) (t : ι) :
    ∃ P : Measure (ι → E), IsProbabilityMeasure P ∧ RealizesGridEvents Q K {t} P := by
  let f (z : E) (_ : ι) := z
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_id
  refine ⟨(Q t).map f,(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,?_⟩
  intro J hJ u hu hl B _
  have he : u = t := Finset.mem_singleton.mp hu
  subst u
  have he : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
    (hl i hi).ne (Finset.mem_singleton.mp (hJ hi))
  subst J
  simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true,Set.ofPred_true,
    Measure.restrict_univ,transitionEvent_empty]
  rw [Measure.map_map (measurable_pi_apply t) hf]
  exact Measure.map_id

/-- Finite-dimensional laws obtained by adding the last date. At every step the
previous coordinates remain fixed. -/
theorem IsConsistentTransitionFamily.exists_grid [Nonempty E] [∀ t, IsProbabilityMeasure (Q t)]
    (hc : IsConsistentTransitionFamily Q K) (I : Finset ι) :
    ∃ P : Measure (ι → E), IsProbabilityMeasure P ∧ RealizesGridEvents Q K I P := by
  induction I using Finset.induction_on_max with
  | empty =>
    exact ⟨Measure.dirac (fun _ => Classical.arbitrary E),inferInstance,
      fun _ _ _ hu => (Finset.notMem_empty _ hu).elim⟩
  | insert t I ht ih =>
    rcases I.eq_empty_or_nonempty with hI|hI
    · subst I
      exact probability_singleton_grid Q K t
    let s := I.max' hI
    have hs : s ∈ I := Finset.max'_mem I hI
    have hm : ∀ i ∈ I, i ≤ s := fun i hi => Finset.le_max' I i hi
    obtain ⟨P,hP,h⟩ := ih
    have hmK := hc.markov s t
    obtain ⟨R,hR,he⟩ := exists_appendTransition P s t (K s t)
    refine ⟨R,hR,?_⟩
    intro J hJ u hu hl B hB
    have hut : u ≤ t := (Finset.mem_insert.mp hu).elim Eq.le fun h => (ht u h).le
    have hn : t ∉ J := fun hj => hut.not_gt (hl t hj)
    have hJI : J ⊆ I := fun j hj =>
      (Finset.mem_insert.mp (hJ hj)).resolve_left fun e => hn (e ▸ hj)
    by_cases h' : u = t
    · subst u
      exact (he J hn B hB).2.trans (h.next hc hs hm (ht s hs) hJI B hB)
    exact ((he J hn B hB).1 u h').trans
      (h J hJI u ((Finset.mem_insert.mp hu).resolve_left h') hl B hB)

end DufetelleMath.MeasureTheory
