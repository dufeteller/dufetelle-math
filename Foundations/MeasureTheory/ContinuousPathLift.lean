/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! Lifting a product law to continuous paths from coordinatewise modifications. -/

open MeasureTheory ProbabilityTheory TopologicalSpace

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- Coordinatewise equality almost everywhere is sufficient here. The null set
need not be independent of time, since finite restrictions determine a product law. -/
theorem exists_continuous_lift_of_modification {ι E : Type*}
    [TopologicalSpace ι] [SecondCountableTopology ι] [LocallyCompactSpace ι]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure (ι → E)} [IsProbabilityMeasure P]
    (Y : ι → (ι → E) → E) (hc : ∀ ω, Continuous (fun t => Y t ω))
    (hm : ∀ t, Measurable (Y t) ∧ Y t =ᵐ[P] fun ω => ω t) :
    ∃ R : Measure C(ι,E), IsProbabilityMeasure R ∧ R.map (fun f : C(ι,E) => (f : ι → E)) = P := by
  let Z (ω : ι → E) : C(ι,E) := ⟨fun t => Y t ω,hc ω⟩
  have hz : Measurable Z := ContinuousMap.measurable_iff_eval.mpr fun t => (hm t).1
  have hf : Measurable (fun f : C(ι,E) => (f : ι → E)) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  refine ⟨P.map Z,(Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance,?_⟩
  rw [Measure.map_map hf hz]
  have hy : Measurable (fun ω t => Y t ω) := Measurable.of_eval fun t => (hm t).1
  have he : P.map (fun ω t => Y t ω) = P.map (fun ω : ι → E => fun t => ω t) := by
    refine (map_eq_iff_forall_finset_map_restrict_eq (𝓧 := fun _ : ι => E)
      (X := Y) (Y := fun t ω => ω t) hy.aemeasurable measurable_id.aemeasurable).mpr ?_
    intro I
    refine Measure.map_congr ?_
    have hi : ∀ᵐ ω ∂P, ∀ t : I, Y t.val ω = ω t.val := ae_all_iff.mpr fun t => (hm t.val).2
    exact hi.mono fun ω hω => funext hω
  exact he.trans Measure.map_id

end DufetelleMath.MeasureTheory
