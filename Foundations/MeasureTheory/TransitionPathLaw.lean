/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.EventProjective
import Foundations.MeasureTheory.FiniteTransitionLaws

/-! Path laws for transition families satisfying the composition identity almost everywhere. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]

variable {Q : ι → Measure E} {K : ι → ι → Kernel E E} {P : Measure (ι → E)}

private theorem grid_last_probability (P : Measure (ι → E)) (J : Finset ι) (s : ι)
    (B : ι → Set E) (hB : MeasurableSet (B s)) :
    P {ω | ∀ j ∈ insert s J, ω j ∈ B j} =
      (P.restrict {ω | ∀ j ∈ J, ω j ∈ B j}).map (fun ω => ω s) (B s) := by
  have he := congrArg (fun M : Measure E => M univ) (restrict_grid_last P J s B hB)
  simpa only [Measure.map_apply (measurable_pi_apply s) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] using he

private theorem grid_probability_eq {I J : Finset ι} {R : Measure (ι → E)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hp : RealizesGridEvents Q K I P) (hr : RealizesGridEvents Q K J R) (hJI : J ⊆ I)
    (B : ι → Set E) (hB : ∀ i, MeasurableSet (B i)) :
    P {ω | ∀ j ∈ J, ω j ∈ B j} = R {ω | ∀ j ∈ J, ω j ∈ B j} := by
  rcases J.eq_empty_or_nonempty with h|h
  · subst J
    simp
  let s := J.max' h
  have hs : s ∈ J := J.max'_mem h
  have hl (j : ι) (hj : j ∈ J.erase s) : j < s := J.lt_max'_of_mem_erase_max' h hj
  have hj := Finset.erase_subset s J
  have eq := grid_last_probability P (J.erase s) s B (hB s)
  rw [Finset.insert_erase hs,hp _ (hj.trans hJI) _ (hJI hs) hl B hB] at eq
  have eq' := grid_last_probability R (J.erase s) s B (hB s)
  rw [Finset.insert_erase hs,hr _ hj _ hs hl B hB] at eq'
  exact eq.trans eq'.symm

/-- The state at any date after finitely many observations has the law given
by successive restrictions and transitions. -/
def HasTransitionLaw (Q : ι → Measure E) (K : ι → ι → Kernel E E) (P : Measure (ι → E)) : Prop :=
  ∀ (I : Finset ι) (t : ι), (∀ i ∈ I, i < t) →
    ∀ B : ι → Set E, (∀ i, MeasurableSet (B i)) →
      (P.restrict {ω | ∀ i ∈ I, ω i ∈ B i}).map (fun ω => ω t) =
        transitionEvent Q K B I t

/-- Construct the law on the full product σ-algebra from transition identities
which hold for each triple almost everywhere under its first marginal. -/
theorem IsConsistentTransitionFamily.exists_pathLaw [TopologicalSpace E] [PolishSpace E]
    [BorelSpace E] [Nonempty E] [∀ t, IsProbabilityMeasure (Q t)]
    (hc : IsConsistentTransitionFamily Q K) :
    ∃ P : Measure (ι → E), IsProbabilityMeasure P ∧ HasTransitionLaw Q K P := by
  choose R hR hg using hc.exists_grid
  obtain ⟨P,hP,h⟩ := exists_eventProjectiveLimit R
    (fun I J hJI => grid_probability_eq (hg I) (hg J) hJI)
  refine ⟨P,hP,?_⟩
  intro I t hl B hB
  rw [← hg (insert t I) I (Finset.subset_insert t I) t (Finset.mem_insert_self _ _) hl B hB]
  ext1 A hA
  let D (i : ι) := if i = t then A else B i
  have hD (i : ι) : MeasurableSet (D i) := by
    unfold D
    split
    · exact hA
    exact hB i
  have hd : D t = A := ite_eq_left rfl
  have he : {ω : ι → E | ∀ i ∈ I, ω i ∈ D i} = {ω | ∀ i ∈ I, ω i ∈ B i} := by
    ext ω
    simp only [mem_ofPred_eq]
    exact forall_congr' fun i => forall_congr' fun hi =>
      by rw [show D i = B i from ite_eq_right (hl i hi).ne]
  have hr := h (insert t I) D hD
  rw [grid_last_probability P I t D (hD t), grid_last_probability (R _) I t D (hD t),
    hd,he] at hr
  exact hr

theorem HasTransitionLaw.marginal (h : HasTransitionLaw Q K P) (t : ι) :
    P.map (fun ω => ω t) = Q t := by
  simpa using h ∅ t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)

theorem HasTransitionLaw.transition (h : HasTransitionLaw Q K P) {s t : ι} (hst : s < t)
    {A : Set E} (hA : MeasurableSet A) :
    (P.restrict {ω | ω s ∈ A}).map (fun ω => ω t) = K s t ∘ₘ (Q s).restrict A := by
  have he := h {s} t (by simpa) (fun _ => A) (fun _ => hA)
  have he' := transitionEvent_insert Q K (fun _ => A) (s := s) (I := ∅) (by simp) t
  simpa using he.trans he'

end DufetelleMath.MeasureTheory
