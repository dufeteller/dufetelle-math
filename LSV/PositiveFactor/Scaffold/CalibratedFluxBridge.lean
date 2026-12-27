/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.CommonLaw
import LSV.CompletedConditionalExpectation
import Foundations.MeasureTheory.StrongWeightedProducts
import Foundations.MeasureTheory.CalibratedFluxConvergence

/-! exact nonlinear flux, with variable positive variance weights.
The conditional denominator is not required to be bounded away from zero.
When a and ell are independent of n, use any regularized coefficient record
as the carrier d for these two fields. Do not construct a bounded-eta record
for the genuine limit: its log diffusion is generally unbounded. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston OriginalLSVCoefficientValues

/-- The existing unbounded-multiplier theorem yields the full sequence of
weighted densities, not only an a.e. subsequence. -/
theorem positive_weighted_flux_L1 (T : ℝ)
    (pn hn : ℕ → PositiveSpaceTime → ℝ) (p h : PositiveSpaceTime → ℝ)
    (s C : ℝ) (hs : 1 < s) (hp : FluxConvergesL1 T pn p)
    (hpn0 : ∀ n w, 0 ≤ pn n w)
    (hmn : ∀ n, Measurable (hn n)) (hm : Measurable h)
    (ht : ∀ᵐ w ∂positiveCylinder T, Tendsto (fun n => hn n w) atTop (𝓝 (h w)))
    (hmi : ∀ n, Integrable (fun w => |hn n w|^s*pn n w) (positiveCylinder T))
    (hbound : ∀ n, (∫ w, |hn n w|^s*pn n w ∂positiveCylinder T) ≤ C) :
    FluxConvergesL1 T (fun n w => hn n w*pn n w) (fun w => h w*p w) := by
  obtain ⟨hi,hin,hconv⟩ := weighted_products_from_strong_L1 pn hn p h s C hs
    hp.approximants_integrable hp.integrable (fun n => (hmn n).aestronglyMeasurable)
    hm.aestronglyMeasurable (fun n => ae_of_all _ (hpn0 n)) ht hmi hbound hp.tendsto
  exact ⟨hi,hin,hconv⟩

/-- In particular, a Borel log variance can be fixed in n. The only required
moment exponent is any s>1 satisfying the strict inverse budget. -/
theorem positive_variance_weight_L1 (T : ℝ)
    (dn : ℕ → OriginalLSVCoefficientValues) (d : OriginalLSVCoefficientValues)
    (pn : ℕ → PositiveSpaceTime → ℝ) (p : PositiveSpaceTime → ℝ)
    (s C : ℝ) (hs : 1 < s) (hp : FluxConvergesL1 T pn p)
    (hpn0 : ∀ n w, 0 ≤ pn n w)
    (ht : ∀ᵐ w ∂positiveCylinder T, Tendsto (fun n => (dn n).ell w) atTop (𝓝 (d.ell w)))
    (hmi : ∀ n, Integrable (fun w => Real.exp ((dn n).ell w)^s*pn n w) (positiveCylinder T))
    (hbound : ∀ n, (∫ w, Real.exp ((dn n).ell w)^s*pn n w ∂positiveCylinder T) ≤ C) :
    FluxConvergesL1 T (fun n w => Real.exp ((dn n).ell w)*pn n w)
      (fun w => Real.exp (d.ell w)*p w) := by
  apply positive_weighted_flux_L1 T pn (fun n w => Real.exp ((dn n).ell w)) p
    (fun w => Real.exp (d.ell w)) s C hs hp hpn0
    (fun n => (dn n).ell_measurable.exp) d.ell_measurable.exp
    (ht.mono (fun w hw => (Real.continuous_exp.tendsto (d.ell w)).comp hw))
  · intro n
    simpa only [abs_of_pos (Real.exp_pos _)] using hmi n
  · intro n
    simpa only [abs_of_pos (Real.exp_pos _)] using hbound n

/-- Calibrated quotient flux for the real G0 denominator. Unlike the Heston
private specialization, the variance field may change with n and no strict
positivity of the limiting price marginal is assumed. -/
theorem positive_completed_flux_L1 (T : ℝ)
    (dn : ℕ → OriginalLSVCoefficientValues) (d : OriginalLSVCoefficientValues)
    (pn : ℕ → PositiveSpaceTime → ℝ) (p : PositiveSpaceTime → ℝ)
    (hpm : Measurable p) (hpnm : ∀ n, Measurable (pn n))
    (hp0 : ∀ w, 0 ≤ p w) (hpn0 : ∀ n w, 0 ≤ pn n w)
    (hp : FluxConvergesL1 T pn p)
    (hV : FluxConvergesL1 T (fun n w => Real.exp ((dn n).ell w)*pn n w)
      (fun w => Real.exp (d.ell w)*p w)) :
    FluxConvergesL1 T (fun n => (dn n).wholeSpaceCompletedFlux (pn n))
      (d.wholeSpaceCompletedFlux p) := by
  let Ψ := (compactTimeMeasure T).prod (volume : Measure ℝ)
  let Ω := Ψ.prod (volume : Measure ℝ)
  let shift : ((ℝ×ℝ)×ℝ) ≃ᵐ (ℝ×(ℝ×ℝ)) := MeasurableEquiv.prodAssoc
  have hm := measurePreserving_prodAssoc (compactTimeMeasure T) (volume : Measure ℝ) (volume : Measure ℝ)
  let ps := fun w => p (shift w)
  let psn := fun n w => pn n (shift w)
  let V := fun w => Real.exp (d.ell (shift w))
  let Vn := fun n w => Real.exp ((dn n).ell (shift w))
  let q := fun tx => ∫ y, ps (tx,y) ∂volume
  let qn := fun n tx => ∫ y, psn n (tx,y) ∂volume
  have hpsi : Integrable ps Ω := hm.integrable_comp_of_integrable hp.integrable
  have hpni (n : ℕ) : Integrable (psn n) Ω := hm.integrable_comp_of_integrable (hp.approximants_integrable n)
  have hps0 : ∀ᵐ w ∂Ω, 0≤ps w := ae_of_all _ (fun w => hp0 (shift w))
  have hpsn0 (n : ℕ) : ∀ᵐ w ∂Ω, 0≤psn n w := ae_of_all _ (fun w => hpn0 n (shift w))
  have hVi : Integrable (fun w => V w*ps w) Ω := hm.integrable_comp_of_integrable hV.integrable
  have hVni (n : ℕ) : Integrable (fun w => Vn n w*psn n w) Ω :=
    hm.integrable_comp_of_integrable (hV.approximants_integrable n)
  have hPL1 : Tendsto (fun n => ∫ w,|psn n w-ps w| ∂Ω) atTop (𝓝 0) :=
    hp.tendsto.congr' (Eventually.of_forall (fun n =>
      (hm.integral_comp' (fun w => |pn n w-p w|)).symm))
  have hVL1 : Tendsto (fun n => ∫ w,|Vn n w*psn n w-V w*ps w| ∂Ω) atTop (𝓝 0) :=
    hV.tendsto.congr' (Eventually.of_forall (fun n =>
      (hm.integral_comp' (fun w => |Real.exp ((dn n).ell w)*pn n w-Real.exp (d.ell w)*p w|)).symm))
  have hv : ∀ᵐ w ∂Ω, ps w≠0 → 0<V w := ae_of_all _ (fun w _=>Real.exp_pos _)
  have hvn : ∀ n, ∀ᵐ w ∂Ω, psn n w≠0 → 0<Vn n w := fun _ => ae_of_all _ (fun w _=>Real.exp_pos _)
  have hc := Calibration.flux_L1_tendsto_nonnegative_marginal psn Vn ps V qn q hpni hpsi hpsn0 hps0
    hvn hv hVni hVi (fun _ => Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl hPL1 hVL1
  have hVm : Measurable V := d.ell_measurable.exp.comp shift.measurable
  have hVnm (n : ℕ) : Measurable (Vn n) := (dn n).ell_measurable.exp.comp shift.measurable
  have hpsm : Measurable ps := hpm.comp shift.measurable
  have hpsnm (n : ℕ) : Measurable (psn n) := (hpnm n).comp shift.measurable
  have hP := (Calibration.completedConditionalMoment_ae_identification ps V hpsm hVm
    hpsi hps0 hv hVi).2
  have hN (n : ℕ) := (Calibration.completedConditionalMoment_ae_identification (psn n) (Vn n)
    (hpsnm n) (hVnm n) (hpni n) (hpsn0 n) (hvn n) (hVni n)).2
  have hi := (DufetelleMath.Probability.completed_conditional_moment_calibration ps V hpsm hVm hpsi hps0 hv hVi).1
  have hiN (n : ℕ) := (DufetelleMath.Probability.completed_conditional_moment_calibration
    (psn n) (Vn n) (hpsnm n) (hVnm n) (hpni n) (hpsn0 n) (hvn n) (hVni n)).1
  refine ⟨(hm.integrable_comp_emb shift.measurableEmbedding).mp hi,
    fun n => (hm.integrable_comp_emb shift.measurableEmbedding).mp (hiN n),?_⟩
  apply hc.congr'
  exact Eventually.of_forall (fun n => by
    change (∫ w, |Calibration.flux (ν := volume) (psn n) (Vn n) (qn n) w-
      Calibration.flux (ν := volume) ps V q w| ∂Ω) =
        ∫ w, |(dn n).wholeSpaceCompletedFlux (pn n) w-d.wholeSpaceCompletedFlux p w|
          ∂(compactTimeMeasure T).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
    rw [← hm.integral_comp' (fun w =>
      |(dn n).wholeSpaceCompletedFlux (pn n) w-d.wholeSpaceCompletedFlux p w|)]
    apply integral_congr_ae
    filter_upwards [hP,hN n] with w hw hn
    change |Calibration.flux (ν:=volume) (psn n) (Vn n) (qn n) w-
      Calibration.flux (ν:=volume) ps V q w| =
      |Vn n w*psn n w/Calibration.completedConditionalMoment (ν:=volume) (psn n) (Vn n) w.1-
        V w*ps w/Calibration.completedConditionalMoment (ν:=volume) ps V w.1|
    rw [hw,hn])

/-- Exact conditional expectation on the time-price/factor product. This is
an occupation identity, not a claim at all deterministic times. The scalar
marginal identity at every time is proved separately by PositiveCommonLimit. -/
theorem positive_exact_conditional_occupation (T : ℝ)
    (d : OriginalLSVCoefficientValues) (p : PositiveSpaceTime → ℝ)
    (hpm : Measurable p) (hp0 : ∀ w, 0 ≤ p w)
    (hp : Integrable p (positiveCylinder T))
    (hV : Integrable (fun w => Real.exp (d.ell w)*p w) (positiveCylinder T)) :
    let shift : ((ℝ×ℝ)×ℝ) ≃ᵐ (ℝ×(ℝ×ℝ)) := MeasurableEquiv.prodAssoc
    let Ψ := (compactTimeMeasure T).prod (volume : Measure ℝ)
    let Ω := Ψ.prod (volume : Measure ℝ)
    let κ := Ω.withDensity (fun w => ENNReal.ofReal (p (shift w)))
    let V := fun w => Real.exp (d.ell (shift w))
    (fun w => d.wholeSpaceConditionalMoment p w.1) =ᵐ[κ]
      κ[V|MeasurableSpace.comap (Prod.fst : (ℝ×ℝ)×ℝ→ℝ×ℝ) inferInstance] := by
  intro shift Ψ Ω κ V
  have hm := measurePreserving_prodAssoc (compactTimeMeasure T) (volume : Measure ℝ) (volume : Measure ℝ)
  let ps := fun w => p (shift w)
  have hpsi : Integrable ps Ω := hm.integrable_comp_of_integrable hp
  have hVi : Integrable (fun w => V w*ps w) Ω := hm.integrable_comp_of_integrable hV
  exact Calibration.completedConditionalMoment_condExp ps V (hpm.comp shift.measurable)
    (d.ell_measurable.exp.comp shift.measurable) hpsi (fun w => hp0 (shift w))
    (fun _ => Real.exp_pos _) hVi

/-- Time-only normalization cancels fibrewise on positive-moment fibres.
No claim is made about the arbitrary completion on null fibres. -/
theorem positive_normalization_quotient
    (p V : (ℝ × ℝ) × ℝ → ℝ) (x : ℝ × ℝ) (z c : ℝ) (hc : 0 < c)
    (hM : 0 < Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p V
      (fun tx => ∫ y, p (tx,y)) x) :
    c * V (x,z) / Calibration.completedConditionalMoment (ν := (volume : Measure ℝ)) p
      (fun w => c * V w) x = V (x,z) /
      Calibration.completedConditionalMoment (ν := (volume : Measure ℝ)) p V x := by
  have hm : Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p
      (fun w => c * V w) (fun tx => ∫ y, p (tx,y)) x =
      c * Calibration.conditionalMoment (ν := (volume : Measure ℝ)) p V
        (fun tx => ∫ y, p (tx,y)) x := by
    unfold Calibration.conditionalMoment Calibration.moment
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    ring
  have hMc := mul_pos hc hM
  simp only [Calibration.completedConditionalMoment, hm, if_pos hM, if_pos hMc]
  field_simp [hc.ne', hM.ne']

end
end LSV.PositiveFactor.Scaffold
