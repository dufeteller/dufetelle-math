/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FluxLimit
import Foundations.MeasureTheory.ConditionalLaw
import Foundations.MeasureTheory.CompletedFibreCondExp

/-!
# One Borel denominator for the flux limit and for the process

The law on paths will be supplied by superposition. All conditional
identities here concern the same density and time slices of that law.
The conclusion is for almost every time, including integrability.
-/

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

namespace Model
variable (d : Model)

abbrev clock := (volume : Measure ℝ).restrict (Icc 0 d.T)
abbrev plane := (volume : Measure ℝ).prod d.factor

def slice (p : Cylinder → ℝ) (t : ℝ) (w : ℝ × ℝ) : ℝ := p ((t,w.1),w.2)

def sliceLaw (p : Cylinder → ℝ) (t : ℝ) :=
  d.plane.withDensity (fun w => ENNReal.ofReal (slice p t w))

/-- The factor integral is used only on the physical interval, including
when the same density is given arbitrary values outside the domain. -/
def denominator (p : Cylinder → ℝ) : ℝ × ℝ → ℝ :=
  Calibration.completedConditionalMoment (ν := d.factor) p (d.V ∘ point)

def effective (p : Cylinder → ℝ) (z : Cylinder) : ℝ :=
  d.a z.1 * d.V (point z) / d.denominator p z.1

theorem denom_positive (p : Cylinder → ℝ) (tx : ℝ × ℝ) : 0 < d.denominator p tx :=
  Calibration.completedConditionalMoment_positive _ _ _

theorem denom_measurable {p : Cylinder → ℝ} (hp : Measurable p) :
    Measurable (d.denominator p) :=
  Calibration.completedConditionalMoment_measurable _ _ hp (d.mV.comp measurable_point)

theorem effective_positive (A : Target d) (p : Cylinder → ℝ) {z : Cylinder}
    (hz : point z ∈ d.domain) : 0 < d.effective p z :=
  div_pos (mul_pos (A.amin_pos.trans_le (A.bounds _ hz.1 _).1)
    (d.V_pos _ hz.1 _ _ hz.2)) (d.denom_positive p z.1)

theorem measurable_effective {p : Cylinder → ℝ} (hp : Measurable p) :
    Measurable (d.effective p) :=
  ((d.ma.comp measurable_fst).mul (d.mV.comp measurable_point)).div
    ((d.denom_measurable hp).comp measurable_fst)

theorem base_eq : d.base = d.clock.prod (volume : Measure ℝ) := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (Icc 0 d.T) univ
    rw [Measure.restrict_univ] at h
    exact h.symm

theorem slice_integrable {f : Cylinder → ℝ} (hf : Integrable f d.cylinder) :
    ∀ᵐ t ∂d.clock, Integrable (slice f t) d.plane := by
  have he := d.base_eq
  have hi : Integrable f ((d.clock.prod (volume : Measure ℝ)).prod d.factor) := by
    rw [← he]
    exact hf
  have hm := (measurePreserving_prodAssoc d.clock (volume : Measure ℝ) d.factor).symm
    MeasurableEquiv.prodAssoc
  exact (hm.integrable_comp_of_integrable hi).prod_right_ae

end Model

variable {d : Model} {P : Potential d} {D : Directions d}
  {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}

/-- The diagonal and mixed fluxes are represented by the same positive
completion, even if the price marginal vanishes on an exceptional fibre. -/
theorem DensityLimit.effective_fluxes (H : DensityLimit P pn p) (B : Bounds P D)
    (A : Target d) (hp : Measurable p) :
    (d.priceFlux p =ᵐ[d.cylinder] fun z => d.effective p z * p z) ∧
    (d.mixedFlux p =ᵐ[d.cylinder] fun z =>
      d.rho (point z) * d.eta (point z) * Real.sqrt (d.effective p z) * p z) := by
  obtain ⟨_,_,_,_,hv⟩ := H.calibrated B
  have hid := (Calibration.completedConditionalMoment_ae_identification p
    (d.V ∘ point) hp (d.mV.comp measurable_point) H.strong.1 H.limit_nonnegative
    (d.ae_variance_positive.mono fun _ hz _ => hz) hv).2
  have he : d.priceFlux p =ᵐ[d.cylinder] fun z => d.effective p z * p z := by
    filter_upwards [hid] with z hz
    change d.V (point z) * p z / d.denominator p z.1 = d.calibrated p z at hz
    rw [Model.priceFlux, ← hz, Model.effective]
    ring
  refine ⟨he,?_⟩
  filter_upwards [d.ae_domain,H.limit_nonnegative,he] with z hz h0 h
  exact d.mixed_eq hz h0 _ (d.effective_positive A p hz).le h

/-- Transport the exact moment under the time slices of any process with
the specified density. This neither constructs a path law nor identifies
an arbitrary solution of a nonlinear martingale problem. -/
theorem DensityLimit.process_moment (H : DensityLimit P pn p) (B : Bounds P D)
    (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hlaw : ∀ᵐ t ∂d.clock, μ.map (Z t) = d.sliceLaw p t) :
    Measurable (d.denominator p) ∧ (∀ tx, 0 < d.denominator p tx) ∧
    ∀ᵐ t ∂d.clock,
      Integrable (fun ω => d.V (t,Z t ω)) μ ∧
      Integrable (fun ω => d.denominator p (t,(Z t ω).1)) μ ∧
      (fun ω => d.denominator p (t,(Z t ω).1)) =ᵐ[μ]
        μ[fun ω => d.V (t,Z t ω) | MeasurableSpace.comap (fun ω => (Z t ω).1) inferInstance] := by
  refine ⟨d.denom_measurable hp,d.denom_positive p,?_⟩
  obtain ⟨_,_,_,_,hv⟩ := H.calibrated B
  have ht : ∀ᵐ t ∂d.clock, t ∈ Icc 0 d.T := ae_restrict_mem measurableSet_Icc
  filter_upwards [hlaw,d.slice_integrable H.strong.1,d.slice_integrable hv,ht]
    with t he hi hvi ht'
  let v : ℝ × ℝ → ℝ := fun w => d.V (t,w)
  let m := fun x => d.denominator p (t,x)
  have hvm : Measurable v := d.mV.comp (measurable_const.prodMk measurable_id)
  have hmm : Measurable m := (d.denom_measurable hp).comp (measurable_const.prodMk measurable_id)
  have hpm : Measurable (Model.slice p t) :=
    hp.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hpos : ∀ᵐ w ∂d.plane, Model.slice p t w ≠ 0 → 0 < v w := by
    have hy : ∀ᵐ y ∂d.factor, y ∈ d.I := ae_restrict_mem d.isOpen.measurableSet
    exact (Measure.quasiMeasurePreserving_snd.ae hy).mono fun _ hw _ => d.V_pos t ht' _ _ hw
  have hi' : Integrable (fun w => v w * Model.slice p t w) d.plane := hvi
  have hnon : ∀ w, 0 ≤ Model.slice p t w := fun _ => hp0 _
  have hiV := Calibration.completedConditionalMoment_law_integrability_of_pos_on_support
    (Model.slice p t) v hpm hvm hi hnon hpos hi'
  have hcond := Calibration.completedConditionalMoment_condExp_of_pos_on_support
    (Model.slice p t) v hpm hvm hi hnon hpos hi'
  have : IsFiniteMeasure (d.sliceLaw p t) := isFiniteMeasure_withDensity_ofReal hi.2
  have htr := DufetelleMath.MeasureTheory.conditional_expectation_of_observable_law μ
    (d.sliceLaw p t) (Z t) (hZ t) he Prod.fst measurable_fst v m hmm.stronglyMeasurable hiV.1 hcond
  have hvμ : Integrable v (μ.map (Z t)) := he.symm ▸ (show Integrable v (d.sliceLaw p t) from hiV.1)
  exact ⟨(integrable_map_measure hvm.aestronglyMeasurable (hZ t).aemeasurable).mp hvμ,
    integrable_condExp.congr htr.symm,htr⟩

end
end LSV.Interval
