/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.CharacteristicIndependence

/-! Independence of a vector from independence of all its linear projections. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace LSV

/-- The vector law on each past event is determined by the scalar laws of
its continuous linear projections on that same event. -/
theorem indep_of_all_linear_projections {Ω E : Type*}
    (𝒢 : MeasurableSpace Ω) [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → E) (hX : Measurable X)
    (h : ∀ L : StrongDual ℝ E,
      Indep 𝒢 (MeasurableSpace.comap (L ∘ X) (inferInstance : MeasurableSpace ℝ)) μ) :
    Indep 𝒢 (MeasurableSpace.comap X inferInstance) μ := by
  let ν := μ.map X
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine (hasLaw_indep_of_restricted_maps 𝒢 μ ν X hX ?_).2
  intro a ha
  have hfin : IsFiniteMeasure (μ a • ν) := ⟨by simp [ν, measure_lt_top]⟩
  apply Measure.ext_of_charFunDual
  funext L
  simp only [charFunDual_eq_charFun_map_one]
  congr 1
  rw [Measure.map_smul (μ a) L.continuous.measurable.aemeasurable]
  change ((μ.restrict a).map X).map L = μ a • ((μ.map X).map L)
  rw [Measure.map_map L.continuous.measurable hX, Measure.map_map L.continuous.measurable hX]
  ext s hs
  have hm := L.continuous.measurable.comp hX
  rw [Measure.map_apply hm hs, Measure.smul_apply, Measure.map_apply hm hs,
    Measure.restrict_apply (hm hs)]
  rw [Set.inter_comm, (Indep_iff _ _ μ).1 (h L) a ((L ∘ X) ⁻¹' s) ha
    ((comap_measurable (L ∘ X)) hs)]
  rfl

end LSV
