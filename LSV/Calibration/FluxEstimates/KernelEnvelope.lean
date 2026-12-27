/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.SmoothingAssembly

open MeasureTheory Set Filter
open scoped ENNReal
namespace LSV.FluxEstimates
noncomputable section
variable {B : Type*} [MeasurableSpace B] (μb : Measure B) [SFinite μb]

theorem shiftAverage_nonnegative (κ : Measure ℝ) (f : B×ℝ→ℝ)
    (hf0 : ∀ w,0≤f w) (w : B×ℝ) : 0≤shiftAverage κ f w :=
  integral_nonneg (fun z=>hf0 (w.1,w.2-z))

-- Translate the same conull set for every shift and use product AE; never
-- take an uncountable intersection of shifted null sets.
theorem shiftAverage_preserves_envelope (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (f : B×ℝ→ℝ) (G : B→ℝ) (hf : Measurable f) (hG : Measurable G)
    (hb : ∀ᵐ w ∂μb.prod volume, f w≤G w.1)
    (hfin : ∀ᵐ w ∂μb.prod volume, Integrable (fun z=>f (w.1,w.2-z)) κ) :
    ∀ᵐ w ∂μb.prod volume, shiftAverage κ f w≤G w.1 := by
  have hm : Measurable (fun z : ℝ×(B×ℝ)=>f (z.2.1,z.2.2-z.1)) :=
    hf.comp (measurable_snd.fst.prodMk (measurable_snd.snd.sub measurable_fst))
  have he : ∀ᵐ z ∂κ.prod (μb.prod volume),f (z.2.1,z.2.2-z.1)≤G z.2.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm (hG.comp measurable_snd.fst))).mpr
    exact ae_of_all _ (fun z=>by
      have hp := ((MeasurePreserving.id μb).prod (measurePreserving_add_right volume (-z))).quasiMeasurePreserving.ae hb
      filter_upwards [hp] with w hw
      change f (w.1,w.2 + (-z)) ≤ G w.1 at hw
      change f (w.1,w.2-z) ≤ G w.1
      simpa only [sub_eq_add_neg] using hw)
  have hs := (Measure.measurePreserving_swap (μ:=μb.prod volume) (ν:=κ)).quasiMeasurePreserving.ae he
  filter_upwards [hfin,Measure.ae_ae_of_ae_prod hs] with w hw hwG
  have h := integral_mono_ae hw (integrable_const (G w.1)) hwG
  simpa only [shiftAverage,integral_const,probReal_univ,one_smul] using h

end
end LSV.FluxEstimates
