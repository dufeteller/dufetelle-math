/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.CompletedFibreCondExp
import LSV.BorelCompletedCalibration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV.Calibration
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The completed conditional moment has the correct weighted marginal,
also on zero-mass fibres. This is the identity needed for conditional
expectation, distinct from the calibrated-flux identity. -/
theorem completedConditionalMoment_weighted_marginal
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀z,0≤p z) (hV : ∀z,0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν)) :
    ∀ᵐx∂μ,completedConditionalMoment (ν:=ν) p V x*(∫y,p (x,y) ∂ν)=
      ∫y,V (x,y)*p (x,y) ∂ν :=
  completedConditionalMoment_weighted_marginal_of_pos_on_support p V hpm hVm hp hp0
    (ae_of_all _ fun z _ => hV z) hVp

theorem completedConditionalMoment_weighted_integrable
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀z,0≤p z) (hV : ∀z,0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν)) :
    Integrable (fun z=>completedConditionalMoment (ν:=ν) p V z.1*p z) (μ.prod ν) :=
  completedConditionalMoment_weighted_integrable_of_pos_on_support p V hpm hVm hp hp0
    (ae_of_all _ fun z _ => hV z) hVp

/-- The density-weighted function and its candidate conditional moment
are genuinely integrable under the joint law, without an inverse moment
of the conditional denominator. -/
theorem completedConditionalMoment_law_integrability
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀z,0≤p z) (hV : ∀z,0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν)) :
    let κ:=(μ.prod ν).withDensity (fun z=>ENNReal.ofReal (p z))
    Integrable V κ ∧
      Integrable (fun z=>completedConditionalMoment (ν:=ν) p V z.1) κ :=
  completedConditionalMoment_law_integrability_of_pos_on_support p V hpm hVm hp hp0
    (ae_of_all _ fun z _ => hV z) hVp

/-- Equality on every event determined by the first coordinate. -/
theorem completedConditionalMoment_setIntegral
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀z,0≤p z) (hV : ∀z,0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν))
    (A : Set X) (hA : MeasurableSet A) :
    let κ:=(μ.prod ν).withDensity (fun z=>ENNReal.ofReal (p z))
    (∫z in Prod.fst ⁻¹' A,completedConditionalMoment (ν:=ν) p V z.1 ∂κ)=
      ∫z in Prod.fst ⁻¹' A,V z ∂κ :=
  completedConditionalMoment_setIntegral_of_pos_on_support p V hpm hVm hp hp0
    (ae_of_all _ fun z _ => hV z) hVp A hA

/-- The literal completed quotient is a version of conditional expectation
under the joint density. No positivity of the marginal and no lower bound
or inverse moment of its conditional mean is an input. -/
theorem completedConditionalMoment_condExp
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀z,0≤p z) (hV : ∀z,0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν)) :
    let κ:=(μ.prod ν).withDensity (fun z=>ENNReal.ofReal (p z))
    (fun z=>completedConditionalMoment (ν:=ν) p V z.1)=ᵐ[κ]
      κ[V|MeasurableSpace.comap (Prod.fst : X×Y→X) inferInstance] :=
  completedConditionalMoment_condExp_of_pos_on_support p V hpm hVm hp hp0
    (ae_of_all _ fun z _ => hV z) hVp

end
end LSV.Calibration
