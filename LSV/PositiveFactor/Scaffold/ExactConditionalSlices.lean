/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PhysicalCommonLaw
import LSV.PositiveFactor.Scaffold.CalibratedFluxBridge
import Foundations.MeasureTheory.ConditionalScaling

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

theorem positive_conditional_of_realized_density
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ × ℝ) (hZ : Measurable Z) (p : ℝ × ℝ → ℝ)
    (V : ℝ × ℝ → ℝ) (hVm : Measurable V) (hVp : ∀ z, 0 < V z)
    (hpm : Measurable p) (h0 : 0 ≤ p) (hp : Integrable p (volume : Measure (ℝ × ℝ)))
    (hV : Integrable (fun z => V z * p z) (volume : Measure (ℝ × ℝ)))
    (hLaw : μ.map Z = (volume : Measure (ℝ × ℝ)).withDensity (fun z => ENNReal.ofReal (p z))) :
    let M := Calibration.completedConditionalMoment (ν := (volume : Measure ℝ)) p
      V
    Integrable (fun (u : Ω) => V (Z u)) μ ∧ Integrable (fun u => M (Z u).1) μ ∧
    (fun u => M (Z u).1) =ᵐ[μ]
      μ[(fun u => V (Z u)) | MeasurableSpace.comap (fun u => (Z u).1) inferInstance] := by
  intro M
  have hMm : Measurable M :=
    Calibration.completedConditionalMoment_measurable p V hpm hVm
  let κ := μ.map Z
  let : IsProbabilityMeasure κ := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hp' : Integrable p ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hp
  have hV' : Integrable (fun z => V z * p z) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hV
  have hκ : κ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
      (fun z => ENNReal.ofReal (p z)) := by simpa only [← Measure.volume_eq_prod] using hLaw
  have hi := Calibration.completedConditionalMoment_law_integrability p V hpm hVm hp' h0
    hVp hV'
  have he := Calibration.completedConditionalMoment_condExp p V hpm hVm hp' h0
    hVp hV'
  change Integrable V _ ∧ Integrable (fun z : ℝ × ℝ => M z.1) _ at hi
  change (fun z : ℝ × ℝ => M z.1) =ᵐ[_] _ at he
  rw [← hκ] at hi he
  refine ⟨(integrable_map_measure hVm.aestronglyMeasurable hZ.aemeasurable).1 hi.1,
    (integrable_map_measure (hMm.comp measurable_fst).aestronglyMeasurable hZ.aemeasurable).1 hi.2,
    conditionalExpectation_of_pair_law μ κ Z hZ rfl V M hVm hMm hi.1 hi.2 he⟩


/-- The conditional moment used in the coefficient is the conditional
expectation at almost every deterministic time. No density at t=0 is needed. -/
theorem positive_conditional_slices {T : ℝ} {hT : 0 < T}
    {Qn : ℕ → ProbabilityMeasure (PositivePath T)} {pn : ℕ → PositiveSpaceTime → ℝ}
    {μlog : ProbabilityMeasure (ℝ × ℝ)} {q : Icc (0 : ℝ) T → ProbabilityMeasure ℝ}
    (C : PositiveCommonLimit T hT Qn pn μlog q) (d : OriginalLSVCoefficientValues)
    (hV : Integrable (fun w => Real.exp (d.ell w)*C.density w) (positiveCylinder T)) :
    let Q := (C.physicalLaw : Measure (PositivePath T))
    let Z := fun (t : ℝ) (u : PositivePath T) => u (scalarTimeClamp T hT.le t)
    let V := fun (t : ℝ) (u : PositivePath T) =>
      Real.exp (d.ell (t,((Z t u).1,Real.log (Z t u).2)))
    let M := d.wholeSpaceConditionalMoment C.density
    ∀ᵐ t ∂compactTimeMeasure T,
      Integrable (V t) Q ∧ Integrable (fun u => M (t,(Z t u).1)) Q ∧
      (fun u => M (t,(Z t u).1)) =ᵐ[Q]
        Q[V t | MeasurableSpace.comap (fun u => (Z t u).1) inferInstance] := by
  intro Q Z V M
  filter_upwards [C.density_slices,C.integrable.prod_right_ae,hV.prod_right_ae] with t ht hp hvt
  let f := fun u : PositivePath T => ((Z t u).1,Real.log (Z t u).2)
  have hf : Measurable f := (ContinuousMap.measurable_eval _).fst.prodMk
    ((ContinuousMap.measurable_eval _).snd.log)
  have hmap : Q.map f = (volume : Measure (ℝ × ℝ)).withDensity
      (fun z => ENNReal.ofReal (C.density (t,z))) := by
    change ((C.pathLaw : Measure (PositivePath T)).map physicalPath).map f = _
    rw [Measure.map_map hf physicalPath_continuous.measurable]
    have he : f ∘ physicalPath = Z t := by
      funext u
      simp [f,Z,physicalPath_apply,Real.log_exp]
    rw [he]
    exact ht
  let v := fun z : ℝ × ℝ => Real.exp (d.ell (t,z))
  have hv : Measurable v := d.ell_measurable.exp.comp (measurable_const.prodMk measurable_id)
  have hh := positive_conditional_of_realized_density Q f hf (fun z => C.density (t,z)) v hv
    (fun z => Real.exp_pos _) (C.measurable.comp (measurable_const.prodMk measurable_id))
    (fun z => C.nonnegative (t,z)) hp hvt hmap
  have hM : (fun u => M (t,(Z t u).1)) =
      (fun u => Calibration.completedConditionalMoment (ν := (volume : Measure ℝ))
        (fun z => C.density (t,z)) v (f u).1) := by
    funext u
    rfl
  rw [hM]
  refine ⟨hh.1, hh.2.1, ?_⟩
  exact hh.2.2

/-- Use the existing deterministic scaling theorem; no bound or time
regularity of the normalization is imposed. -/
theorem positive_conditional_scaling {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (Q : Measure[mΩ] Ω) (m : MeasurableSpace Ω) (c : ℝ) (V M : Ω → ℝ)
    (hv : @Integrable ℝ _ _ Ω mΩ V Q) (hM : @Integrable ℝ _ _ Ω mΩ M Q)
    (h : M =ᵐ[Q] @condExp Ω ℝ m mΩ _ _ Q V) :
    @Integrable ℝ _ _ Ω mΩ (fun u => c*V u) Q ∧
    @Integrable ℝ _ _ Ω mΩ (fun u => c*M u) Q ∧
    (fun u => c*M u) =ᵐ[Q] @condExp Ω ℝ m mΩ _ _ Q (fun u => c*V u) :=
  @Calibration.conditional_moment_const_mul Ω mΩ Q m V M c hv hM h

end
end LSV.PositiveFactor.Scaffold
