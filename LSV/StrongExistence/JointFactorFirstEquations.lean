/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalLocalItoIntegral
import LSV.StrongExistence.SpecifiedFactorFirstLaw

/-! Canonicalization of genuine factor-first equations from any weak basis. -/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV

/-- Almost-sure pointwise equality of continuous trajectories has a single
exceptional event, even when the time interval is uncountable. -/
theorem ae_all_eq_of_continuous
    {Ω S E : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [SeparableSpace S]
    [TopologicalSpace E] [T2Space E] (μ : Measure Ω)
    (f g : Ω → S → E)
    (hcont : ∀ᵐ w ∂μ, Continuous (f w) ∧ Continuous (g w))
    (heq : ∀ t, ∀ᵐ w ∂μ, f w t = g w t) :
    ∀ᵐ w ∂μ, ∀ t, f w t = g w t := by
  obtain ⟨D,hDc,hDd⟩ := exists_countable_dense S
  let : Countable D := hDc.to_subtype
  have he : ∀ᵐ w ∂μ, ∀ t : D, f w t = g w t := ae_all_iff.2 (fun t => heq t)
  filter_upwards [hcont,he] with w hw h
  have hc : IsClosed {t | f w t = g w t} := isClosed_eq hw.1 hw.2
  have hs : closure D ⊆ {t | f w t = g w t} := closure_minimal (fun t ht => h ⟨t,ht⟩) hc
  intro t
  exact hs (hDd t)


namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The factor drift term is absolutely time integrable on almost every
trajectory, as required in the weak SDE. -/
def HasIntegrableFactorDrift (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    (b : ℝ × ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → VectorPath d.T) : Prop :=
  ∀ᵐ w ∂μ, IntegrableOn
    (fun s => b (s,(X w (scalarTimeClamp d.T hT s)).2)) (Ioc 0 d.T)

theorem measurableSet_integrable_factor_drift (hT : 0 ≤ d.T)
    (b : ℝ × ℝ → ℝ) (hb : Measurable b) :
    MeasurableSet {z : VectorPath d.T | IntegrableOn
      (fun s => b (s,(z (scalarTimeClamp d.T hT s)).2)) (Ioc 0 d.T)} := by
  let F (z : VectorPath d.T) (s : ℝ) := b (s,(z (scalarTimeClamp d.T hT s)).2)
  have hm : Measurable (Function.uncurry F) := by
    exact hb.comp (measurable_snd.prodMk (by fun_prop))
  exact measurableSet_integrable hm.stronglyMeasurable

theorem HasIntegrableFactorDrift.map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {Q : Measure Ω'} {Z : Ω → Ω'} {X : Ω' → VectorPath d.T}
    {b : ℝ × ℝ → ℝ} (hb : Measurable b) (hX : Measurable X)
    (hZ : HasLaw Z Q μ) (h : d.HasIntegrableFactorDrift hT.le b μ (X ∘ Z)) :
    d.HasIntegrableFactorDrift hT.le b Q X := by
  unfold HasIntegrableFactorDrift at h ⊢
  rw [← hZ.map_eq]
  exact (ae_map_iff hZ.aemeasurable (hX (d.measurableSet_integrable_factor_drift hT.le b hb))).2 h

theorem HasIntegrableFactorDrift.pullback {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {Q : Measure Ω'} {Z : Ω → Ω'} {X : Ω' → VectorPath d.T}
    {b : ℝ × ℝ → ℝ} (hZ : HasLaw Z Q μ) (h : d.HasIntegrableFactorDrift hT.le b Q X) :
    d.HasIntegrableFactorDrift hT.le b μ (X ∘ Z) := by
  unfold HasIntegrableFactorDrift at h ⊢
  rw [← hZ.map_eq] at h
  exact ae_of_ae_map hZ.aemeasurable h

/-- A solution on an arbitrary basis yields the same actual stochastic
equations on the completed joint state and noise filtration. The absolute
integrability of the drift is the usual pathwise requirement on the
Lebesgue term in the weak SDE. -/
theorem HasSpecifiedFactorFirstEquations.on_joint_path_space
    {Ω : Type*} [MeasurableSpace Ω] (c : FactorFirstCoefficients)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hind : ∀ s t, s ≤ t → Indep (ℱ s)
      (MeasurableSpace.comap (fun w => W w t - W w s) inferInstance) μ)
    (hSDE : d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ X
      (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hDrift : d.HasIntegrableFactorDrift hT.le c.factorDrift μ X) :
    let Q := μ.map (fun w => (X w,W w))
    let 𝒢 := relativeCompletedFiltration Q (jointFactorPathFiltration d.T)
    d.HasSpecifiedFactorFirstEquations hT.le c Q 𝒢 Prod.fst
      (fun t z => (z.2 t).1) (fun t z => (z.2 t).2) := by
  intro Q 𝒢
  let Z : Ω → JointFactorPaths d.T := fun w => (X w,W w)
  have hW (t) : Measurable[ℱ t] (fun w => W w t) :=
    (hB.stronglyAdapted t).measurable.prodMk (hU.stronglyAdapted t).measurable
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
  have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t => (hW t).mono (ℱ.le t) le_rfl)
  have hZm : Measurable Z := hXm.prodMk hWm
  have hZ : HasLaw Z Q μ := ⟨hZm.aemeasurable,rfl⟩
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  have hp (t) : Measurable[ℱ t,jointFactorPathFiltration d.T t] Z :=
    jointFactorPath_measurable_past ℱ X W hX hW t
  have hstate : StronglyAdapted (jointFactorPathFiltration d.T)
      (fun t (z : JointFactorPaths d.T) => z.1 t) :=
    fun t => (jointFactor_state_eval_measurable t).stronglyMeasurable
  obtain ⟨hBc,hUc,_⟩ := jointFactorPath_brownian hT.le μ ℱ X W hX hW hB hU hind
  obtain ⟨J,K,L,hJ,hK,hL,hE⟩ := hSDE
  have hdesc (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f) (e : ℝ × ℝ → ℝ)
      (he : Continuous e) (hW : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => e (W w t)))
      (hV : FiniteHorizonBrownian d.T hT.le Q (jointFactorPathFiltration d.T) (fun t (z : JointFactorPaths d.T) => e (z.2 t)))
      (A : Ω → C(Icc (0 : ℝ) d.T, ℝ))
      (hA : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => e (W w t))
        (d.progressiveRealExtension hT.le (fun t w => f (t.val,X w t))) A) :
      ∃ A' : JointFactorPaths d.T → C(Icc (0 : ℝ) d.T, ℝ),
        d.IsContinuousLocalUnitClockItoIntegral hT.le Q 𝒢 (fun t z => e (z.2 t))
          (d.progressiveRealExtension hT.le (fun t z => f (t.val,z.1 t))) A' ∧
        ∀ᵐ w ∂μ, ∀ t, A' (Z w) t = A w t := by
    obtain ⟨A',hA',heq⟩ := IsContinuousLocalUnitClockItoIntegral.descend
      (hT := hT) ℱ (jointFactorPathFiltration d.T) Z hZm hZ hp _ _ _ hW hV (fun w => he.comp (W w).continuous)
      (fun z => he.comp z.2.continuous) (ae_of_all _ (fun _ _ => rfl))
      (adapted_path_coefficient_progressive (jointFactorPathFiltration d.T) Prod.fst hstate f hf) A hA
    exact ⟨A',hA',heq⟩
  obtain ⟨J',hJ',hj⟩ := hdesc c.priceB c.priceB_measurable Prod.fst continuous_fst hB hBc J hJ
  obtain ⟨K',hK',hk⟩ := hdesc c.priceU c.priceU_measurable Prod.snd continuous_snd hU hUc K hK
  obtain ⟨L',hL',hl⟩ := hdesc (fun p => c.factorDiffusion (p.1,p.2.2))
    (c.factorDiffusion_measurable.comp (measurable_fst.prodMk measurable_snd.snd))
    Prod.fst continuous_fst hB hBc L hL
  let drift (p : ℝ × (ℝ × ℝ)) := c.factorDrift (p.1,p.2.2)
  have hd : Measurable drift :=
    c.factorDrift_measurable.comp (measurable_fst.prodMk measurable_snd.snd)
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let pf (z : JointFactorPaths d.T) (t : Icc (0 : ℝ) d.T) := Real.exp (z.1 t).1
  let pg (z : JointFactorPaths d.T) (t : Icc (0 : ℝ) d.T) := pf z t₀ + J' z t + K' z t
  let yf (z : JointFactorPaths d.T) (t : Icc (0 : ℝ) d.T) := (z.1 t).2
  let yg (z : JointFactorPaths d.T) (t : Icc (0 : ℝ) d.T) :=
    yf z t₀ + planarPathCoefficientIntegral drift d.T hT.le t.val z.1 + L' z t
  have hep : ∀ t, ∀ᵐ z ∂Q, pf z t = pg z t := by
    intro t
    have hm (t : Icc (0 : ℝ) d.T) : Measurable (fun z => pf z t) :=
      ((ContinuousMap.measurable_eval t).comp measurable_fst).fst.exp
    apply (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun (hm t)
      (((hm t₀).add ((ContinuousMap.measurable_eval t).comp hJ'.measurable)).add
        ((ContinuousMap.measurable_eval t).comp hK'.measurable)))).2
    filter_upwards [hE,hj,hk] with w hw hJw hKw
    change pf (Z w) t = pg (Z w) t
    simpa only [pf,pg,Z,hJw t,hKw t] using (hw t).1
  have hey : ∀ t, ∀ᵐ z ∂Q, yf z t = yg z t := by
    intro t
    have hm (t : Icc (0 : ℝ) d.T) : Measurable (fun z => yf z t) :=
      ((ContinuousMap.measurable_eval t).comp measurable_fst).snd
    apply (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun (hm t)
      (((hm t₀).add ((planarPathCoefficientIntegral_measurable d.T hT.le drift hd t.val).comp
        measurable_fst)).add ((ContinuousMap.measurable_eval t).comp hL'.measurable)))).2
    filter_upwards [hE,hl] with w hw hLw
    change yf (Z w) t = yg (Z w) t
    simpa only [yf,yg,Z,hLw t,drift,t₀] using (hw t).2
  have hDrift' := hDrift.map (hT := hT) c.factorDrift_measurable measurable_fst hZ
  have hpc (z) : Continuous (pf z) := Real.continuous_exp.comp (continuous_fst.comp z.1.continuous)
  have hyc : ∀ᵐ z ∂Q, Continuous (yf z) ∧ Continuous (yg z) := by
    filter_upwards [hDrift'] with z hz
    have hzi := hz.congr_set_ae (Ioc_ae_eq_Icc (μ := volume)).symm
    have hc := (intervalIntegral.continuousOn_primitive hzi).domRestrict
    exact ⟨continuous_snd.comp z.1.continuous,(continuous_const.add hc).add (L' z).continuous⟩
  have hp := ae_all_eq_of_continuous Q pf pg
    (ae_of_all _ (fun z => ⟨hpc z,(continuous_const.add (J' z).continuous).add (K' z).continuous⟩)) hep
  have hy := ae_all_eq_of_continuous Q yf yg hyc hey
  exact ⟨J',K',L',hJ',hK',hL',(hp.and hy).mono (fun _ hh t => ⟨hh.1 t,hh.2 t⟩)⟩

end OriginalLSVCoefficientValues
end LSV
