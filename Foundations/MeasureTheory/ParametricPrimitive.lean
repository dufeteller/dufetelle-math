/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Measurability of an interval primitive with an external parameter. -/

open MeasureTheory Set
set_option autoImplicit false

namespace LSV

/-- The spatial primitive of a jointly measurable function is jointly
measurable in the parameter and the upper endpoint. -/
theorem measurable_parametric_primitive {E : Type*} [MeasurableSpace E]
    (a : ℝ) (D : E × ℝ → ℝ) (hD : Measurable D) :
    Measurable (fun w : E × ℝ => ∫ y in a..w.2, D (w.1, y)) := by
  let g := fun w : (E × ℝ) × ℝ => D (w.1.1, w.2)
  let A : Set ((E × ℝ) × ℝ) := {w | a < w.2 ∧ w.2 ≤ w.1.2}
  let B : Set ((E × ℝ) × ℝ) := {w | w.1.2 < w.2 ∧ w.2 ≤ a}
  have hg : Measurable g := hD.comp (measurable_fst.fst.prodMk measurable_snd)
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.snd)
  have hB : MeasurableSet B := (measurableSet_lt measurable_fst.snd measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have hA' := (hg.indicator hA).stronglyMeasurable.integral_prod_right' (ν := volume)
  have hB' := (hg.indicator hB).stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hA'.measurable.sub hB'.measurable using 1
  funext w
  have ha : (fun y => A.indicator g (w, y)) = (Ioc a w.2).indicator (fun y => D (w.1, y)) := by
    funext y
    rfl
  have hb : (fun y => B.indicator g (w, y)) = (Ioc w.2 a).indicator (fun y => D (w.1, y)) := by
    funext y
    rfl
  change (∫ y in a..w.2, D (w.1, y)) = (∫ y, A.indicator g (w, y)) -
    (∫ y, B.indicator g (w, y))
  rw [ha, hb, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
  rfl

end LSV
