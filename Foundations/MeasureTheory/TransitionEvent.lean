/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Propagation of finite strings of events under almost everywhere consistent transitions. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]

/-- Transition consistency under the actual one-time marginals. The exceptional set
in the composition identity may depend on all three dates. -/
structure IsConsistentTransitionFamily (Q : ι → Measure E) (K : ι → ι → Kernel E E) : Prop where
  markov : ∀ s t, IsMarkovKernel (K s t)
  marginal : ∀ s t, s ≤ t → K s t ∘ₘ Q s = Q t
  compose : ∀ s t u, s ≤ t → t ≤ u → (K t u ∘ₖ K s t : Kernel E E) =ᵐ[Q s] K s u

variable (Q : ι → Measure E) (K : ι → ι → Kernel E E) (B : ι → Set E)

/-- Work backwards in the list of observation dates, adding each restriction
at the corresponding intermediate state. -/
noncomputable def transitionEventList : List ι → ι → Measure E
  | [], t => Q t
  | s :: L, t => K s t ∘ₘ (transitionEventList L s).restrict (B s)

/-- Terminal measure with all earlier observation events imposed. -/
noncomputable def transitionEvent (I : Finset ι) (t : ι) : Measure E :=
  transitionEventList Q K B (I.sort (· ≥ ·)) t

@[simp] theorem transitionEvent_empty (t : ι) :
    transitionEvent Q K B ∅ t = Q t := by
  simp [transitionEvent,transitionEventList]

theorem transitionEvent_insert {s : ι} {I : Finset ι} (hs : ∀ i ∈ I, i < s) (t : ι) :
    transitionEvent Q K B (insert s I) t =
      K s t ∘ₘ (transitionEvent Q K B I s).restrict (B s) := by
  have hn : s ∉ I := fun h => (hs s h).false
  unfold transitionEvent
  rw [Finset.sort_insert (· ≥ ·) (fun i hi => (hs i hi).le) hn,transitionEventList]

variable {Q K}

theorem IsConsistentTransitionFamily.event_le (h : IsConsistentTransitionFamily Q K)
    (I : Finset ι) (t : ι) (ht : ∀ i ∈ I, i < t) :
    transitionEvent Q K B I t ≤ Q t := by
  induction I using Finset.induction_on_max generalizing t with
  | empty => exact (transitionEvent_empty Q K B t).le
  | insert s I hs ih =>
    rw [transitionEvent_insert Q K B hs,← h.marginal s t (ht s (Finset.mem_insert_self _ _)).le]
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.bind_apply hA (K s t).aemeasurable,Measure.bind_apply hA (K s t).aemeasurable]
    exact lintegral_mono' (Measure.restrict_le_self.trans (ih s hs)) le_rfl

/-- An unobserved intermediate date can be removed. Domination by the true marginal
permits the exceptional set in the transition identity to depend on this date. -/
theorem IsConsistentTransitionFamily.event_comp (h : IsConsistentTransitionFamily Q K)
    (I : Finset ι) {s t : ι} (hs : ∀ i ∈ I, i < s) (hst : s ≤ t) :
    K s t ∘ₘ transitionEvent Q K B I s = transitionEvent Q K B I t := by
  induction I using Finset.induction_on_max with
  | empty => simpa only [transitionEvent_empty] using h.marginal s t hst
  | insert r I hr _ =>
    rw [transitionEvent_insert Q K B hr,transitionEvent_insert Q K B hr,Measure.comp_assoc]
    have hle := (Measure.restrict_le_self (s := B r)).trans (h.event_le B I r hr)
    exact Measure.comp_congr ((Measure.absolutelyContinuous_of_le hle).ae_eq
      (h.compose r s t (hs r (Finset.mem_insert_self _ _)).le hst))

end DufetelleMath.MeasureTheory
