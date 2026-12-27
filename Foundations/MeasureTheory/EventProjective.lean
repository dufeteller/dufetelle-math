/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProjectiveExtension
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! Extension of consistent finite event laws to a single measure on the path space. -/

open MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [MeasurableSpace E]

private theorem map_restrict_event (μ : Measure (ι → E)) (I : Finset ι)
    (B : ι → Set E) (hB : ∀ i, MeasurableSet (B i)) :
    μ.map (I.restrict (π := fun _ => E)) (univ.pi fun i : I => B i) =
      μ {ω | ∀ i ∈ I, ω i ∈ B i} := by
  rw [Measure.map_apply (Finset.measurable_restrict I)
    (MeasurableSet.pi countable_univ fun i _ => hB i)]
  congr 1
  ext ω
  rw [mem_preimage, mem_univ_pi, mem_ofPred_eq]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.prop⟩

private theorem map_restrict_eq_of_events (μ ν : Measure (ι → E))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (I : Finset ι)
    (h : ∀ B : ι → Set E, (∀ i, MeasurableSet (B i)) →
      μ {ω | ∀ i ∈ I, ω i ∈ B i} = ν {ω | ∀ i ∈ I, ω i ∈ B i}) :
    μ.map (I.restrict (π := fun _ => E)) = ν.map (I.restrict (π := fun _ => E)) := by
  refine ext_of_generate_finite _ (generateFrom_pi (α := fun _ : I => E)).symm
    isPiSystem_pi ?_ (by rw [measure_univ, measure_univ])
  rintro _ ⟨S, hS, rfl⟩
  classical
  let B (i : ι) := if hi : i ∈ I then S ⟨i, hi⟩ else univ
  have hb (i : ι) : MeasurableSet (B i) := by
    unfold B
    split
    · exact hS _ (mem_univ _)
    · exact MeasurableSet.univ
  have he : S = fun i : I => B i := by
    funext i
    unfold B
    rw [dite_eq_left i.prop]
  rw [he, map_restrict_event μ I B hb, map_restrict_event ν I B hb]
  exact h B hb

/-- Finite path measures consistent on coordinate events determine a single probability
law realizing all of those events, with no countability assumption on the index type. -/
theorem exists_eventProjectiveLimit [TopologicalSpace E] [PolishSpace E]
    [BorelSpace E] [Nonempty E]
    (P : Finset ι → Measure (ι → E)) [∀ I, IsProbabilityMeasure (P I)]
    (h : ∀ (I J : Finset ι), J ⊆ I → ∀ B : ι → Set E, (∀ i, MeasurableSet (B i)) →
      P I {ω | ∀ i ∈ J, ω i ∈ B i} = P J {ω | ∀ i ∈ J, ω i ∈ B i}) :
    ∃ μ : Measure (ι → E), IsProbabilityMeasure μ ∧ ∀ (I : Finset ι) (B : ι → Set E),
      (∀ i, MeasurableSet (B i)) →
        μ {ω | ∀ i ∈ I, ω i ∈ B i} = P I {ω | ∀ i ∈ I, ω i ∈ B i} := by
  let Q (I : Finset ι) : Measure (I → E) := (P I).map (I.restrict (π := fun _ => E))
  have hQ : IsProjectiveMeasureFamily (α := fun _ : ι => E) Q := by
    intro I J hJI
    unfold Q
    rw [Measure.map_map (Finset.measurable_restrict₂ hJI) (Finset.measurable_restrict I),
      Finset.restrict₂_comp_restrict]
    exact (map_restrict_eq_of_events (P I) (P J) J (h I J hJI)).symm
  obtain ⟨μ, hμ, hlim⟩ := exists_projectiveLimit_polish hQ
  refine ⟨μ, hμ, fun I B hB => ?_⟩
  rw [← map_restrict_event μ I B hB, hlim I]
  exact map_restrict_event (P I) I B hB

end DufetelleMath.MeasureTheory
