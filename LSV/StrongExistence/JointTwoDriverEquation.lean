/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.JointFactorFirstEquations
import LSV.StrongExistence.SpecifiedTwoDriverEquation

/-! The two local integrals of a specified coordinate descend to the
joint state and Brownian path law. -/

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

set_option maxHeartbeats 3200000 in
/-- Moving a coordinate equation to its joint state and noise law requires
only the pathwise integrability of its drift. -/
theorem HasTwoDriverCoordinate.on_joint_path_space
    {Ω : Type*} [MeasurableSpace Ω] {c : TwoDriverScalarCoefficients} {i : ℝ × ℝ → ℝ}
    (hi : Continuous i)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hind : ∀ s t, s ≤ t → Indep (ℱ s)
      (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ)
    (hSDE : d.HasTwoDriverCoordinate hT.le c i μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hDrift : ∀ S : VectorPath d.T, IntegrableOn
      (fun s => c.drift (s,S (scalarTimeClamp d.T hT.le s))) (Ioc 0 d.T)) :
    let Q := μ.map (fun w => (X w,W w))
    let 𝒢 := relativeCompletedFiltration Q (jointFactorPathFiltration d.T)
    d.HasTwoDriverCoordinate hT.le c i Q 𝒢 Prod.fst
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
  obtain ⟨J,K,hJ,hK,hE⟩ := hSDE
  have hdesc (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f) (e : ℝ × ℝ → ℝ)
      (he : Continuous e) (hW : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => e (W w t)))
      (hV : FiniteHorizonBrownian d.T hT.le Q (jointFactorPathFiltration d.T) (fun t (z : JointFactorPaths d.T) => e (z.2 t)))
      (A : Ω → C(Icc (0 : ℝ) d.T, ℝ))
      (hA : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => e (W w t))
        (d.progressiveRealExtension hT.le (fun t w => f (t.val,X w t))) A) :
      ∃ A' : JointFactorPaths d.T → C(Icc (0 : ℝ) d.T, ℝ),
        d.IsContinuousLocalUnitClockItoIntegral hT.le Q 𝒢 (fun t z => e (z.2 t))
          (d.progressiveRealExtension hT.le (fun t z => f (t.val,z.1 t))) A' ∧
        ∀ᵐ w ∂μ, ∀ t, A' (Z w) t = A w t :=
    IsContinuousLocalUnitClockItoIntegral.descend
      (hT := hT) ℱ (jointFactorPathFiltration d.T) Z hZm hZ hp _ _ _ hW hV (fun w => he.comp (W w).continuous)
      (fun z => he.comp z.2.continuous) (ae_of_all _ (fun _ _ => rfl))
      (adapted_path_coefficient_progressive (jointFactorPathFiltration d.T) Prod.fst hstate f hf) A hA
  obtain ⟨J',hJ',hj⟩ := hdesc c.diffusion₁ c.diffusion₁_measurable Prod.fst continuous_fst hB hBc J hJ
  obtain ⟨K',hK',hk⟩ := hdesc c.diffusion₂ c.diffusion₂_measurable Prod.snd continuous_snd hU hUc K hK
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let u (z : JointFactorPaths d.T) (t : Icc (0 : ℝ) d.T) := i (z.1 t)
  let v (z : JointFactorPaths d.T) (t : Icc (0 : ℝ) d.T) :=
    u z t₀ + (J' z t + K' z t) + planarPathCoefficientIntegral c.drift d.T hT.le t.val z.1
  have huv (t : Icc (0 : ℝ) d.T) : ∀ᵐ z ∂Q, u z t = v z t := by
    have hm (t : Icc (0 : ℝ) d.T) : Measurable (fun z => u z t) :=
      hi.measurable.comp ((ContinuousMap.measurable_eval t).comp measurable_fst)
    have hvm : Measurable (fun z => v z t) :=
      ((hm t₀).add (((ContinuousMap.measurable_eval t).comp hJ'.measurable).add
        ((ContinuousMap.measurable_eval t).comp hK'.measurable))).add
        ((planarPathCoefficientIntegral_measurable d.T hT.le c.drift c.drift_measurable t.val).comp measurable_fst)
    apply (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun (hm t) hvm)).2
    filter_upwards [hE,hj,hk] with w hw hJw hKw
    simpa only [u,v,Z,hJw t,hKw t] using hw t
  have hc : ∀ᵐ z ∂Q, Continuous (u z) ∧ Continuous (v z) := by
    refine ae_of_all _ fun z => ⟨hi.comp z.1.continuous,?_⟩
    have hz := (hDrift z.1).congr_set_ae (Ioc_ae_eq_Icc (μ := volume)).symm
    exact (continuous_const.add ((J' z).continuous.add (K' z).continuous)).add
      ((intervalIntegral.continuousOn_primitive hz).domRestrict)
  exact ⟨J',K',hJ',hK',ae_all_eq_of_continuous Q u v hc huv⟩

end LSV.OriginalLSVCoefficientValues
