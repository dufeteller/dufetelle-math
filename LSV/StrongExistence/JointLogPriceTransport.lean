/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.JointFactorFirstEquations

/-! Transport of the two log-price integrals and their drift identity. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The logarithmic price equation with the two factor-first drivers. -/
def HasFactorFirstLogPriceEquation (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    (b k l : ℝ × (ℝ × ℝ) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath d.T) (B U : Icc (0 : ℝ) d.T → Ω → ℝ) : Prop :=
  ∃ J K : Ω → C(Icc (0 : ℝ) d.T, ℝ),
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ B
      (d.progressiveRealExtension hT (fun t w => k (t.val,X w t))) J ∧
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ U
      (d.progressiveRealExtension hT (fun t w => l (t.val,X w t))) K ∧
    (∀ᵐ w ∂μ, IntegrableOn
      (fun s => b (s,X w (scalarTimeClamp d.T hT s))) (Ioc 0 d.T)) ∧
    ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT⟩).1 +
        planarPathCoefficientIntegral b d.T hT t.val (X w) + J w t + K w t

/-- The absolutely integrable time primitive is continuous on the
horizon. Its version as a random continuous path is measurable. -/
private theorem exists_coefficientPrimitive_path
    {T : ℝ} (hT : 0 ≤ T) (b : ℝ × (ℝ × ℝ) → ℝ) (hb : Measurable b) :
    ∃ G : VectorPath T → C(Icc (0 : ℝ) T,ℝ), Measurable G ∧
      ∀ p : VectorPath T, IntegrableOn
        (fun s => b (s,p (scalarTimeClamp T hT s))) (Ioc 0 T) →
        ∀ t : Icc (0 : ℝ) T, G p t = planarPathCoefficientIntegral b T hT t.val p := by
  classical
  let F (p : VectorPath T) (s : ℝ) := b (s,p (scalarTimeClamp T hT s))
  let A := {p : VectorPath T | IntegrableOn (F p) (Ioc 0 T)}
  have hm : Measurable (Function.uncurry F) := hb.comp (measurable_snd.prodMk (by fun_prop))
  have hA : MeasurableSet A := measurableSet_integrable hm.stronglyMeasurable
  let G (p : VectorPath T) : C(Icc (0 : ℝ) T,ℝ) :=
    if h : p ∈ A then
      ⟨fun t => planarPathCoefficientIntegral b T hT t.val p, by
        have hp : IntegrableOn (F p) (Ioc 0 T) volume := h
        have hi : IntegrableOn (F p) (Icc 0 T) volume :=
          hp.congr_set_ae (Ioc_ae_eq_Icc (μ := volume)).symm
        exact (intervalIntegral.continuousOn_primitive hi).domRestrict⟩
    else ContinuousMap.const _ 0
  refine ⟨G,ContinuousMap.measurable_iff_eval.2 (fun t => ?_),fun p hp t => ?_⟩
  · have hG (p : VectorPath T) : G p t = if p ∈ A then
        planarPathCoefficientIntegral b T hT t.val p else 0 := by
      by_cases hp : p ∈ A
      · rw [show G p = _ from dite_eq_left hp, if_pos hp]
        rfl
      · simp [G,hp]
    simp_rw [hG]
    exact Measurable.ite hA (planarPathCoefficientIntegral_measurable T hT b hb t.val) measurable_const
  · rw [show G p = _ from dite_eq_left (show p ∈ A from hp)]
    rfl

/-- The original log-price equation descends to the joint state and
factor-first noise path law. It also pulls back to any adapted pair
with that joint law, including a strong realization of the same law. -/
theorem HasFactorFirstLogPriceEquation.transport
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (b k l : ℝ × (ℝ × ℝ) → ℝ) (hb : Measurable b) (hk : Measurable k) (hl : Measurable l)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω'))
    (X W : Ω → VectorPath d.T) (Y V : Ω' → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (hY : ∀ t, Measurable[𝒢 t] (fun w => Y w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hBV : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => (V w t).1))
    (hUV : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => (V w t).2))
    (hind : ∀ s t, s ≤ t → Indep (ℱ s)
      (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ)
    (hLaw : IdentDistrib (fun w => (X w,W w)) (fun w => (Y w,V w)) μ ν)
    (hEq : d.HasFactorFirstLogPriceEquation hT.le b k l μ ℱ X
      (fun t w => (W w t).1) (fun t w => (W w t).2)) :
    d.HasFactorFirstLogPriceEquation hT.le b k l ν (relativeCompletedFiltration ν 𝒢) Y
      (fun t w => (V w t).1) (fun t w => (V w t).2) := by
  let A : Ω → JointFactorPaths d.T := fun w => (X w,W w)
  let A' : Ω' → JointFactorPaths d.T := fun w => (Y w,V w)
  let Q := μ.map A
  let ℋ := jointFactorPathFiltration d.T
  let ℋc := relativeCompletedFiltration Q ℋ
  let 𝒢c := relativeCompletedFiltration ν 𝒢
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have hW (t) : Measurable[ℱ t] (fun w => W w t) :=
    (hB.stronglyAdapted t).measurable.prodMk (hU.stronglyAdapted t).measurable
  have hV (t) : Measurable[𝒢 t] (fun w => V w t) :=
    (hBV.stronglyAdapted t).measurable.prodMk (hUV.stronglyAdapted t).measurable
  have hAm : Measurable A :=
    (ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)).prodMk
      (ContinuousMap.measurable_iff_eval.2 (fun t => (hW t).mono (ℱ.le t) le_rfl))
  have hA'm : Measurable A' :=
    (ContinuousMap.measurable_iff_eval.2 (fun t => (hY t).mono (𝒢.le t) le_rfl)).prodMk
      (ContinuousMap.measurable_iff_eval.2 (fun t => (hV t).mono (𝒢.le t) le_rfl))
  have hAQ : HasLaw A Q μ := ⟨hAm.aemeasurable,rfl⟩
  have hA'Q : HasLaw A' Q ν := ⟨hA'm.aemeasurable,hLaw.map_eq.symm⟩
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hAm.aemeasurable).2 inferInstance
  have hp := jointFactorPath_measurable_past ℱ X W hX hW
  have hp' (t : Icc (0 : ℝ) d.T) : Measurable[𝒢c t,ℋc t] A' :=
    measurable_relativeAeSigma_pullback (𝒢 t) (ℋ t) Q ν A' hA'm hA'Q
      (jointFactorPath_measurable_past 𝒢 Y V hY hV t)
  have hstate : StronglyAdapted ℋ (fun t (z : JointFactorPaths d.T) => z.1 t) :=
    fun t => (jointFactor_state_eval_measurable t).stronglyMeasurable
  obtain ⟨hBq,hUq,_⟩ := jointFactorPath_brownian hT.le μ ℱ X W hX hW hB hU hind
  obtain ⟨J,K,hJ,hK,hDrift,hE⟩ := hEq
  have H (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f) (e : ℝ × ℝ → ℝ) (he : Continuous e)
      (hWB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => e (W w t)))
      (hQB : FiniteHorizonBrownian d.T hT.le Q ℋ (fun t (z : JointFactorPaths d.T) => e (z.2 t)))
      (hVB : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => e (V w t)))
      (D : Ω → C(Icc (0 : ℝ) d.T,ℝ))
      (hD : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => e (W w t))
        (d.progressiveRealExtension hT.le (fun t w => f (t.val,X w t))) D) :
      ∃ D' : JointFactorPaths d.T → C(Icc (0 : ℝ) d.T,ℝ), Measurable D' ∧
        (∀ᵐ w ∂μ, ∀ t, D' (A w) t = D w t) ∧
        d.IsContinuousLocalUnitClockItoIntegral hT.le ν 𝒢c (fun t w => e (V w t))
          (d.progressiveRealExtension hT.le (fun t w => f (t.val,Y w t))) (D' ∘ A') := by
    have hu := adapted_path_coefficient_progressive ℋ Prod.fst hstate f hf
    obtain ⟨D',hD',heq⟩ := hD.descend (hT := hT) ℱ ℋ A hAm hAQ hp _ _ _ hWB hQB
      (fun w => he.comp (W w).continuous) (fun z => he.comp z.2.continuous)
      (ae_of_all _ (fun _ _ => rfl)) hu D
    refine ⟨D',hD'.measurable,heq,?_⟩
    have huc : IsStronglyProgressive ℋc (fun t z => f (t.val,z.1 t)) :=
      adapted_path_coefficient_progressive ℋc Prod.fst
        (fun t => (hstate t).mono (le_relativeCompletedFiltration Q ℋ t)) f hf
    exact hD'.pullback (hT := hT) hQB.relativeCompleted.stronglyAdapted
      (fun z => he.comp z.2.continuous) huc A' hA'm hA'Q hp'
      (relativeCompletedFiltration_idempotent ν 𝒢) _ hVB.relativeCompleted
      (fun w => he.comp (V w).continuous) (ae_of_all _ (fun _ _ => rfl))
  obtain ⟨J',hJ'm,hJe,hJ'⟩ := H k hk Prod.fst continuous_fst hB hBq hBV J hJ
  obtain ⟨K',hK'm,hKe,hK'⟩ := H l hl Prod.snd continuous_snd hU hUq hUV K hK
  obtain ⟨D,hDm,hD⟩ := exists_coefficientPrimitive_path hT.le b hb
  let C (z : JointFactorPaths d.T) : C(Icc (0 : ℝ) d.T,ℝ) := ContinuousMap.fst.comp z.1
  let E (z : JointFactorPaths d.T) : C(Icc (0 : ℝ) d.T,ℝ) :=
    ContinuousMap.const _ (C z t₀) + D z.1 + J' z + K' z
  have hCm : Measurable C := ContinuousMap.measurable_iff_eval.2 (fun t =>
    ((ContinuousMap.measurable_eval t).comp measurable_fst).fst)
  have hEm : Measurable E := ContinuousMap.measurable_iff_eval.2 (fun t =>
    ((((ContinuousMap.measurable_eval t₀).comp hCm).add ((ContinuousMap.measurable_eval t).comp
      (hDm.comp measurable_fst))).add ((ContinuousMap.measurable_eval t).comp hJ'm)).add
        ((ContinuousMap.measurable_eval t).comp hK'm))
  have hEQ : ∀ᵐ z ∂Q, C z = E z := by
    apply (ae_map_iff hAm.aemeasurable (measurableSet_eq_fun hCm hEm)).2
    filter_upwards [hE,hDrift,hJe,hKe] with w hw hd hj hk'
    ext t
    change (X w t).1 = (X w t₀).1 + D (X w) t + J' (A w) t + K' (A w) t
    rw [hD (X w) hd t,hj t,hk' t]
    exact hw t
  have hDriftQ : ∀ᵐ z : JointFactorPaths d.T ∂Q, IntegrableOn
      (fun s => b (s,z.1 (scalarTimeClamp d.T hT.le s))) (Ioc 0 d.T) := by
    let F (z : JointFactorPaths d.T) (s : ℝ) := b (s,z.1 (scalarTimeClamp d.T hT.le s))
    have hm : Measurable (Function.uncurry F) := hb.comp (measurable_snd.prodMk (by fun_prop))
    have hs : MeasurableSet {z : JointFactorPaths d.T | IntegrableOn (F z) (Ioc 0 d.T)} :=
      measurableSet_integrable hm.stronglyMeasurable
    exact (ae_map_iff hAm.aemeasurable hs).2 hDrift
  rw [← hA'Q.map_eq] at hEQ hDriftQ
  have hDst := ae_of_ae_map hA'm.aemeasurable hDriftQ
  refine ⟨J' ∘ A',K' ∘ A',hJ',hK',hDst,?_⟩
  filter_upwards [ae_of_ae_map hA'm.aemeasurable hEQ,hDst] with w he hd t
  have hobs := congrArg (fun p : C(Icc (0 : ℝ) d.T,ℝ) => p t) he
  change (Y w t).1 = (Y w t₀).1 + _ + J' (A' w) t + K' (A' w) t
  rw [← hD (Y w) hd t]
  exact hobs

end LSV.OriginalLSVCoefficientValues
