/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.WithDensity

/-! Joint densities from parametrized pushforward laws. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- A measurable family of pushforward densities gives the joint density
relative to the product of the parameter law and the target base measure. -/
theorem map_prod_withDensity_of_fiber_maps
    {A G X : Type*} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace X]
    (μ : Measure A) [SFinite μ] (ν : Measure G) [SFinite ν] (ξ : Measure X) [SFinite ξ]
    (Q : A → G → X) (hQ : Measurable (fun z : A × G => Q z.1 z.2))
    (p : A × X → ℝ≥0∞) (hp : Measurable p)
    (hLaw : ∀ a, ν.map (Q a) = ξ.withDensity (fun x => p (a,x))) :
    (μ.prod ν).map (fun z : A × G => (z.1,Q z.1 z.2)) = (μ.prod ξ).withDensity p := by
  let F := fun z : A × G => (z.1,Q z.1 z.2)
  have hmF : Measurable F := measurable_fst.prodMk hQ
  ext s hs
  rw [Measure.map_apply hmF hs,Measure.prod_apply (hmF hs),withDensity_apply _ hs,← lintegral_indicator hs]
  rw [lintegral_prod _ (hp.indicator hs).aemeasurable]
  apply lintegral_congr
  intro a
  have hU : MeasurableSet (Prod.mk a ⁻¹' s) := measurable_prodMk_left hs
  have ha : Measurable (Q a) := hQ.comp measurable_prodMk_left
  change ν (Q a ⁻¹' (Prod.mk a ⁻¹' s)) = _
  rw [← Measure.map_apply ha hU,hLaw,withDensity_apply _ hU,← lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases hx : (a,x) ∈ s
  · simp only [indicator_of_mem hx,indicator_of_mem (show x ∈ Prod.mk a ⁻¹' s from hx)]
  · simp only [indicator_of_notMem hx,indicator_of_notMem (show x ∉ Prod.mk a ⁻¹' s from hx)]

end DufetelleMath.MeasureTheory
