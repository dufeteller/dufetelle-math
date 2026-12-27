/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.OriginalWholeSpaceMarginalConvergence

/-! Identification of the actual price marginal of a selected periodic
density after recentering and extension by zero. -/

open MeasureTheory Set Filter
set_option autoImplicit false

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- On the centered price cell, integrating the actual joint density
recovers the prescribed scalar density in the same coordinates.
This applies to each index used in the energy and moment estimates. -/
theorem centeredDensity_price_marginal (D : S.StrongDensityLimit) :
    wholeSpaceFactorIntegral (S.centeredDensity D) =ᵐ[
      (activeTimeMeasure g.T).prod (volume.restrict (Icc (-g.initial.Lx/2) (g.initial.Lx/2)))]
      (fun z => g.q (z.1,z.2+g.initial.Lx/2)) := by
  let a := g.initial.Lx/2
  let b := g.initial.Ly/2
  let C := Icc (-g.initial.Lx/2) (g.initial.Lx/2)
  let μ := activeTimeMeasure g.T
  have hC : MeasurableSet C := measurableSet_Icc
  have hq := S.active_prescribed_marginal D.index D.strict_index D.density D.strong
  have he (x : ℝ) (hx : x ∈ C) : x+a ∈ Icc 0 g.initial.Lx := by
    change -g.initial.Lx/2 ≤ x ∧ x ≤ g.initial.Lx/2 at hx
    dsimp [a]
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hpoint (t x : ℝ) (hx : x ∈ C) :
      wholeSpaceFactorIntegral (S.centeredDensity D) (t,x) =
        ∫ y in Icc 0 g.initial.Ly, D.density (t,(x+a,y)) := by
    unfold wholeSpaceFactorIntegral
    let f := fun y => S.centeredDensity D (t,(x,y))
    change (∫ y, f y) = _
    rw [← integral_sub_right_eq_self (μ := volume) f b]
    have hF : (fun y => f (y-b)) =
      (Icc 0 g.initial.Ly).indicator (fun y => D.density (t,(x+a,y))) := by
      funext y
      change (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
        (fun z => D.density (t,z)) (x+a,y-b+b) = _
      rw [sub_add_cancel]
      by_cases hy : y ∈ Icc 0 g.initial.Ly
      · have hz : (x+a,y) ∈ Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly := ⟨he x hx,hy⟩
        rw [indicator_of_mem hz, indicator_of_mem hy]
      · have hz : (x+a,y) ∉ Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly := fun hz => hy hz.2
        rw [indicator_of_notMem hz,indicator_of_notMem hy]
    rw [hF,integral_indicator measurableSet_Icc]
  have hQ : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),
      (∫ y in Icc 0 g.initial.Ly, D.density (t,(x,y))) = g.q (t,x) :=
    Measure.ae_ae_of_ae_prod hq
  have hp : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict C,
      wholeSpaceFactorIntegral (S.centeredDensity D) (t,x) = g.q (t,x+a) := by
    filter_upwards [hQ] with t ht
    have ha := (ae_restrict_iff' measurableSet_Icc).mp ht
    have hshift := (measurePreserving_add_right (volume : Measure ℝ) a).quasiMeasurePreserving.ae ha
    apply (ae_restrict_iff' hC).mpr
    filter_upwards [hshift] with x hx hxC
    exact (hpoint t x hxC).trans (hx (he x hxC))
  have hi : Measurable (wholeSpaceFactorIntegral (S.centeredDensity D)) := ((S.centeredDensity_measurable D).stronglyMeasurable.comp_measurable
    MeasurableEquiv.prodAssoc.measurable).integral_prod_right'.measurable
  have hm : Measurable (fun z : ℝ × ℝ => g.q (z.1,z.2+a)) :=
    g.continuous_q.measurable.comp (measurable_fst.prodMk (measurable_snd.add_const a))
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hi hm)).2 hp

end LSV.ClassicalSelectedFiniteDensitySequence
