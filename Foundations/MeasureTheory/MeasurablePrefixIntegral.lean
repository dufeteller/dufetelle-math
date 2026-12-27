/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Prod

/-! Measurability of time-prefix integrals with parameters. -/

open MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- Integration over a varying calendar prefix is jointly measurable in
the coefficient parameter and the upper endpoint. -/
theorem measurable_prefix_setIntegral
    {A : Type*} [MeasurableSpace A] (F : A × ℝ → ℝ) (hF : Measurable F) :
    Measurable (fun z : A × ℝ => ∫ s in Ioc 0 z.2,F (z.1,s)) := by
  let D : Set ((A × ℝ) × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ z.1.2}
  let G := fun z : (A × ℝ) × ℝ => F (z.1.1,z.2)
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have hG : Measurable G := hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hI := (hG.indicator hD).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
  convert hI using 1
  funext z
  change (∫ s in Ioc 0 z.2,F (z.1,s)) = ∫ s,D.indicator G (z,s)
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ (fun s => by
    change (Ioc 0 z.2).indicator (fun y => F (z.1,y)) s = D.indicator G (z,s)
    by_cases h : s ∈ Ioc (0 : ℝ) z.2
    · rw [indicator_of_mem h,indicator_of_mem (show (z,s) ∈ D from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show (z,s) ∉ D from h)])

end DufetelleMath.MeasureTheory
