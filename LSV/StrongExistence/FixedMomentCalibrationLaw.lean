/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CalibratedScalarMarginal
import Mathlib.Probability.IdentDistrib

/-! Calibration of a specified conditional moment is a property of the
state law, so it is preserved by a law-preserving realization. -/

open MeasureTheory ProbabilityTheory Set Filter

namespace LSV

/-- A specified conditional mean transfers between realizations of one
state law, conditioning on the same measurable observation. -/
theorem conditionalMean_of_identDistrib
    {Ω Ω' E A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → E} {Y : Ω' → E}
    (hX : Measurable X) (hY : Measurable Y) (hLaw : IdentDistrib X Y μ ν)
    (x : E → A) (hx : Measurable x) (V : E → ℝ) (hVm : Measurable V)
    (M : A → ℝ) (hM : Measurable M)
    (ht : Integrable (V ∘ X) μ ∧ (M ∘ x ∘ X) =ᵐ[μ]
      μ[V ∘ X | MeasurableSpace.comap (x ∘ X) inferInstance]) :
    Integrable (V ∘ Y) ν ∧ (M ∘ x ∘ Y) =ᵐ[ν]
      ν[V ∘ Y | MeasurableSpace.comap (x ∘ Y) inferInstance] := by
  let N := M ∘ x
  have hNm : Measurable N := hM.comp hx
  have hN := integrable_condExp.congr ht.2.symm
  have hVY := (hLaw.comp hVm).integrable_snd ht.1
  have hNY := (hLaw.comp hNm).integrable_snd hN
  refine ⟨hVY,?_⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq (hx.comp hY).comap_le hVY
    (fun _ _ _ => hNY.integrableOn)
  · intro A hA _
    obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    have hc : MeasurableSet[MeasurableSpace.comap (x ∘ X) inferInstance] ((x ∘ X) ⁻¹' S) :=
      ⟨S,hS,rfl⟩
    have hpre : MeasurableSet (x ⁻¹' S) := hx hS
    have transport (F : E → ℝ) (hFm : Measurable F) :
        (∫ w in (x ∘ Y) ⁻¹' S, F (Y w) ∂ν) = ∫ w in (x ∘ X) ⁻¹' S, F (X w) ∂μ := by
      calc
        _ = ∫ z in x ⁻¹' S, F z ∂ν.map Y :=
          (setIntegral_map hpre hFm.aestronglyMeasurable hY.aemeasurable).symm
        _ = ∫ z in x ⁻¹' S, F z ∂μ.map X := by rw [hLaw.map_eq]
        _ = _ := setIntegral_map hpre hFm.aestronglyMeasurable hX.aemeasurable
    change (∫ w in (x ∘ Y) ⁻¹' S, N (Y w) ∂ν) = ∫ w in (x ∘ Y) ⁻¹' S, V (Y w) ∂ν
    rw [transport N hNm,transport V hVm]
    calc
      _ = ∫ w in (x ∘ X) ⁻¹' S, μ[V ∘ X | MeasurableSpace.comap (x ∘ X) inferInstance] w ∂μ :=
        setIntegral_congr_ae ((hx.comp hX) hS) (ht.2.mono (fun _ h _ => h))
      _ = _ := setIntegral_condExp (hx.comp hX).comap_le ht.1 hc

  · exact (hM.comp (comap_measurable (x ∘ Y))).stronglyMeasurable.aestronglyMeasurable

/-- Transport the exact conditional variance to another stochastic basis
carrying the same state path law. -/
theorem HasConditionalPriceCalibration.congr_path_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {T : ℝ} (hT : 0 ≤ T) {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → VectorPath T} {Y : Ω' → VectorPath T}
    (hX : Measurable X) (hY : Measurable Y) (hLaw : IdentDistrib X Y μ ν)
    {M : ℝ × ℝ → ℝ} {v : ℝ × (ℝ × ℝ) → ℝ} (hM : Measurable M) (hv : Measurable v)
    (hCal : HasConditionalPriceCalibration hT μ X M v) :
    HasConditionalPriceCalibration hT ν Y M v := by
  filter_upwards [hCal] with t ht
  let eval (z : VectorPath T) := z (scalarTimeClamp T hT t)
  let x (z : VectorPath T) := (eval z).1
  let V (z : VectorPath T) := v (t,eval z)
  have he : Measurable eval := ContinuousMap.measurable_eval _
  exact conditionalMean_of_identDistrib hX hY hLaw x he.fst V
    (hv.comp (measurable_const.prodMk he)) (fun x => M (t,x))
    (hM.comp (measurable_const.prodMk measurable_id)) ht

end LSV
