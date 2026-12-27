/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.ScalarTranslation
import LSV.Calibration.FluxEstimates.ScalarEnvelope
import LSV.Calibration.FluxEstimates.FibreTranslation
import LSV.Calibration.FluxEstimates.AveragedTranslation

open MeasureTheory Set Filter
namespace LSV.FluxEstimates
noncomputable section
variable {B : Type*} [MeasurableSpace B] (μb : Measure B) [SFinite μb]

-- A genuine convolution by the law of the signed shift.
def shiftAverage (κ : Measure ℝ) (f : B×ℝ→ℝ) (w : B×ℝ) : ℝ :=
  ∫ z,f (w.1,w.2-z) ∂κ

def shiftDifference (f : B×ℝ→ℝ) (w : ℝ×(B×ℝ)) : ℝ :=
  f (w.2.1,w.2.2-w.1)-f w.2

theorem shiftAverage_measurable (κ : Measure ℝ) [SFinite κ] (f : B×ℝ→ℝ)
    (hf : Measurable f) : Measurable (shiftAverage κ f) := by
  have hm : Measurable (fun z : (B×ℝ)×ℝ=>f (z.1.1,z.1.2-z.2)) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem shiftDifference_measurable (f : B×ℝ→ℝ) (hf : Measurable f) :
    Measurable (shiftDifference f) := by
  exact (hf.comp (measurable_snd.fst.prodMk (measurable_snd.snd.sub measurable_fst))).sub
    (hf.comp measurable_snd)

-- Quantitative difference for arbitrary probability shift. Only sectional
-- integrability of f; D, not f, must be integrable on the full product.
theorem sectionwise_convolution_error (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (f D : B×ℝ→ℝ) (hf : Measurable f) (hD : Integrable D (μb.prod volume))
    (hm : Integrable (fun z : ℝ=>|z|) κ)
    (hsec : ∀ᵐ b ∂μb, Integrable (fun x=>f (b,x)) volume ∧
      LSV.HasWeakScalarDerivative (fun x=>f (b,x)) (fun x=>D (b,x))) :
    (∀ᵐ w ∂μb.prod volume, Integrable (fun z=>f (w.1,w.2-z)) κ) ∧
    Integrable (fun w=>shiftAverage κ f w-f w) (μb.prod volume) ∧
    (∫ w,|shiftAverage κ f w-f w| ∂μb.prod volume)≤
      (∫ z,|z| ∂κ)*(∫ w,|D w| ∂μb.prod volume) := by
  let E := shiftDifference f
  let C := ∫ w,|D w| ∂μb.prod volume
  have hC : 0≤C := integral_nonneg (fun _=>abs_nonneg _)
  have hs : ∀ z : ℝ, Integrable (fun w=>E (z,w)) (μb.prod volume) ∧
      (∫ w,|E (z,w)| ∂μb.prod volume)≤|z| *C := by
    intro z
    have he : AEStronglyMeasurable (fun w : B×ℝ=>f (w.1,w.2+(-z))-f w) (μb.prod volume) :=
      ((hf.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hf).aestronglyMeasurable
    have hh := fibre_translation_L1 μb f D (-z) hD he (by
      filter_upwards [hsec,hD.prod_right_ae] with b hb hd
      exact ⟨hb.1,scalar_translation _ _ hb.1 hd hb.2 (-z)⟩)
    simpa only [E,shiftDifference,sub_eq_add_neg,abs_neg,C] using hh
  have havg := kernel_difference_bound (μb.prod volume) κ E C hC
    (shiftDifference_measurable f hf).aestronglyMeasurable hm (ae_of_all _ hs)
  have hfin : ∀ᵐ w ∂μb.prod volume, Integrable (fun z=>f (w.1,w.2-z)) κ := by
    filter_upwards [havg.1.prod_left_ae] with w hw
    have hh := hw.add (integrable_const (f w))
    apply hh.congr
    exact ae_of_all _ (fun z=>by dsimp [E,shiftDifference]; ring)
  have hEq : (fun w=>∫ z,E (z,w) ∂κ)=ᵐ[μb.prod volume] (fun w=>shiftAverage κ f w-f w) := by
    filter_upwards [hfin] with w hw
    exact (probability_kernel_difference κ (fun z=>f (w.1,w.2-z)) (f w) hw).symm
  exact ⟨hfin,havg.2.1.congr hEq,by
    rw [← integral_congr_ae (hEq.mono (fun _ h=>congrArg abs h))]
    exact havg.2.2⟩

-- A parameter-only envelope from the actual weak derivative. No choice of
-- jointly measurable continuous representatives is needed.
theorem sectionwise_upper_envelope (f D : B×ℝ→ℝ)
    (hf : Measurable f) (hDm : Measurable D) (hD : Integrable D (μb.prod volume))
    (hsec : ∀ᵐ b ∂μb, Integrable (fun x=>f (b,x)) volume ∧
      LSV.HasWeakScalarDerivative (fun x=>f (b,x)) (fun x=>D (b,x))) :
    Integrable (fun b=>∫ x,|D (b,x)|) μb ∧
    (∀ᵐ w ∂μb.prod volume, f w≤∫ x,|D (w.1,x)|) := by
  refine ⟨hD.abs.integral_prod_left,?_⟩
  have hm : Measurable (fun b=>∫ x,|D (b,x)|) := (continuous_abs.measurable.comp hDm).stronglyMeasurable.integral_prod_right'.measurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hf (hm.comp measurable_fst))).mpr
  filter_upwards [hsec,hD.prod_right_ae] with b hb hd
  exact scalar_upper_from_weak _ _ hb.1 hd hb.2

-- Constant multiplier commutes with the actual convolution. This is valid
-- even on exceptional fibres because integral_const_mul is unconditional;
-- the error estimate separately establishes finiteness a.e.
theorem shiftAverage_const_parameter (κ : Measure ℝ) (f : B×ℝ→ℝ) (v : B→ℝ) (w : B×ℝ) :
    shiftAverage κ (fun w=>v w.1*f w) w=v w.1*shiftAverage κ f w := by
  simp only [shiftAverage,integral_const_mul]

end
end LSV.FluxEstimates
