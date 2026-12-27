/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.JointFactorFirstDecoder
import LSV.StrongExistence.JointTwoDriverEquation
import LSV.StrongExistence.PlanarOneSidedUniqueness

/-! Strong realization of a specified planar law for the common
two-driver equation with one-sided factor drift. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

set_option maxHeartbeats 3500000 in
/-- The joint law of state and Brownian paths can be realized from the
prescribed initial state and inputs. -/
theorem jointTwoDriver_realization_of_local_one_sided
    (p f : TwoDriverScalarCoefficients) (Q : Measure (JointFactorPaths d.T)) [IsProbabilityMeasure Q]
    (hB : FiniteHorizonBrownian d.T hT.le Q (jointFactorPathFiltration d.T) (fun t z => (z.2 t).1))
    (hU : FiniteHorizonBrownian d.T hT.le Q (jointFactorPathFiltration d.T) (fun t z => (z.2 t).2))
    (hind : ∀ s t, s ≤ t → Indep (jointFactorPathFiltration d.T s)
      (MeasurableSpace.comap (fun z : JointFactorPaths d.T => z.2 t-z.2 s) inferInstance) Q)
    (hlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let v : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun z : JointFactorPaths d.T => z.2 t-z.2 s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) Q)
    (hp : d.HasTwoDriverCoordinate hT.le p Prod.fst Q
      (relativeCompletedFiltration Q (jointFactorPathFiltration d.T)) Prod.fst
      (fun t z => (z.2 t).1) (fun t z => (z.2 t).2))
    (hf : d.HasTwoDriverCoordinate hT.le f Prod.snd Q
      (relativeCompletedFiltration Q (jointFactorPathFiltration d.T)) Prod.fst
      (fun t z => (z.2 t).1) (fun t z => (z.2 t).2))
    (hreg : PlanarLocalOneSidedBounds d.T p f)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t - (Z w).2 s) inferInstance) ν)
    (hZinit : IdentDistrib (fun z : JointFactorPaths d.T => z.1 ⟨0,le_rfl,hT.le⟩)
      (fun w => (Z w).1) Q ν)
    (hZlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let v : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun w => (Z w).2 t - (Z w).2 s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) ν)
    (hZB : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).1))
    (hZU : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).2)) :
    ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
      let π := fun w => (G (Z w),(Z w).2)
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      HasLaw π Q ν ∧ (jointFactorInput hT.le ∘ π) =ᵐ[ν] Z ∧
      (∀ t, Measurable[𝒢c t,relativeCompletedFiltration Q (jointFactorPathFiltration d.T) t] π) ∧
      d.HasTwoDriverCoordinate hT.le p Prod.fst ν 𝒢c (G ∘ Z)
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      d.HasTwoDriverCoordinate hT.le f Prod.snd ν 𝒢c (G ∘ Z)
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  let ℱ := relativeCompletedFiltration Q (jointFactorPathFiltration d.T)
  let R := jointFactorDuplicate hT.le Q
  have hI := measurable_jointFactorInput (T := d.T) hT.le
  let : IsProbabilityMeasure (Q.map (jointFactorInput hT.le)) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := by unfold R jointFactorDuplicate duplicateLaw; infer_instance
  let ℱ' := relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) d.T)
  let X := fun w : CoupledVectorPaths (ℝ × ℝ) d.T => (w.2.1,w.1.2)
  let Y := fun w : CoupledVectorPaths (ℝ × ℝ) d.T => (w.2.2,w.1.2)
  have ha (t : Icc (0 : ℝ) d.T) :
      Measurable[ℱ t] (fun z : JointFactorPaths d.T => z.1 t) :=
    (jointFactor_state_eval_measurable t).mono (le_relativeCompletedFiltration Q _ t) le_rfl
  obtain ⟨hBl,hUl,hBU⟩ := jointFactorDuplicate_brownian (hT := hT) Q hB hU hind hlaw
  obtain ⟨hXL,hYL⟩ := jointFactorDuplicate_projections hT.le Q
  have hBcc (w : CoupledVectorPaths (ℝ × ℝ) d.T) :
      Continuous (fun t => (w.1.2 t).1) := continuous_fst.comp w.1.2.continuous
  have hUcc (w : CoupledVectorPaths (ℝ × ℝ) d.T) :
      Continuous (fun t => (w.1.2 t).2) := continuous_snd.comp w.1.2.continuous
  have hcopy (c : TwoDriverScalarCoefficients) (i : ℝ × ℝ → ℝ)
      (h : d.HasTwoDriverCoordinate hT.le c i Q ℱ Prod.fst (fun t z => (z.2 t).1) (fun t z => (z.2 t).2))
      (π : CoupledVectorPaths (ℝ × ℝ) d.T → JointFactorPaths d.T)
      (hπ : Measurable π) (hLaw : HasLaw π Q R) (hπa : ∀ t, Measurable[ℱ' t,ℱ t] π)
      (he : ∀ w, (π w).2 = w.1.2) :
      d.HasTwoDriverCoordinate hT.le c i R ℱ' (Prod.fst ∘ π)
        (fun t w => (w.1.2 t).1) (fun t w => (w.1.2 t).2) :=
    h.pullback (hT := hT) R ℱ' (relativeCompletedFiltration_idempotent R _)
      (fun t => (ha t).stronglyMeasurable) hB.relativeCompleted.stronglyAdapted
      hU.relativeCompleted.stronglyAdapted (fun z => continuous_fst.comp z.2.continuous)
      (fun z => continuous_snd.comp z.2.continuous) π hπ hLaw hπa hBl hUl hBcc hUcc
      (ae_of_all _ (fun w t => by rw [he w])) (ae_of_all _ (fun w t => by rw [he w]))
  have hleft (c : TwoDriverScalarCoefficients) (i : ℝ × ℝ → ℝ)
      (h : d.HasTwoDriverCoordinate hT.le c i Q ℱ Prod.fst (fun t z => (z.2 t).1) (fun t z => (z.2 t).2)) :=
    hcopy c i h X (by dsimp only [X]; fun_prop) hXL
      (fun t => (jointFactorDuplicate_projection_past hT.le Q t).1) (fun _ => rfl)
  have hright (c : TwoDriverScalarCoefficients) (i : ℝ × ℝ → ℝ)
      (h : d.HasTwoDriverCoordinate hT.le c i Q ℱ Prod.fst (fun t z => (z.2 t).1) (fun t z => (z.2 t).2)) :=
    hcopy c i h Y (by dsimp only [Y]; fun_prop) hYL
      (fun t => (jointFactorDuplicate_projection_past hT.le Q t).2) (fun _ => rfl)
  have hXa : StronglyAdapted ℱ' (fun t w => (X w).1 t) := fun t =>
    ((ha t).comp (jointFactorDuplicate_projection_past hT.le Q t).1).stronglyMeasurable
  have hYa : StronglyAdapted ℱ' (fun t w => (Y w).1 t) := fun t =>
    ((ha t).comp (jointFactorDuplicate_projection_past hT.le Q t).2).stronglyMeasurable
  have hinit := (jointFactorDuplicate_initial hT.le Q).mono (fun _ hw => hw.1.trans hw.2.symm)
  have hdiag : ∀ᵐ w ∂R, w.2.1 = w.2.2 :=
    planar_pathwise_unique_of_local_one_sided (hT := hT) (relativeCompletedFiltration_idempotent R _)
      p f hreg (Prod.fst ∘ X) (Prod.fst ∘ Y) hXa hYa _ _ hBl hUl hBcc hUcc hBU
      (hleft p Prod.fst hp) (hright p Prod.fst hp) (hleft f Prod.snd hf) (hright f Prod.snd hf) hinit
  obtain ⟨G,hG,hreal,hfac⟩ := jointFactor_decoder hT.le Q hind hdiag
  have hQ₀ : ∀ᵐ z : JointFactorPaths d.T ∂Q, z.2 ⟨0,le_rfl,hT.le⟩ = 0 :=
    (hB.zero_ae.and hU.zero_ae).mono (fun _ hw => Prod.ext hw.1 hw.2)
  have hZzero : ∀ᵐ w ∂ν, (Z w).2 ⟨0,le_rfl,hT.le⟩ = 0 :=
    (hZB.zero_ae.and hZU.zero_ae).mono (fun _ hw => Prod.ext hw.1 hw.2)
  have hinputs : IdentDistrib (jointFactorInput hT.le) Z Q ν :=
    vector_brownian_input_identDistrib hT.le Q ν (jointFactorPathFiltration d.T) 𝒢 _ _
      (jointFactor_state_eval_measurable _) hZ₀ hZinit Prod.snd (fun w => (Z w).2)
      jointFactor_noise_eval_measurable hZw hQ₀ hZzero hind hZind (fun s t hst =>
        ⟨(hlaw s t hst).aemeasurable,(hZlaw s t hst).aemeasurable,
          (hlaw s t hst).map_eq.trans (hZlaw s t hst).map_eq.symm⟩)
  have hZlaw' : HasLaw Z (Q.map (jointFactorInput hT.le)) ν := ⟨hZ.aemeasurable,hinputs.map_eq.symm⟩
  obtain ⟨hπ,he,ha'⟩ := jointFactor_decoder_pullback hT.le Q ν 𝒢 G hG hreal hfac Z hZ hZlaw' hZ₀ hZw
  have transport (c : TwoDriverScalarCoefficients) (i : ℝ × ℝ → ℝ)
      (h : d.HasTwoDriverCoordinate hT.le c i Q ℱ Prod.fst (fun t z => (z.2 t).1) (fun t z => (z.2 t).2)) :
      d.HasTwoDriverCoordinate hT.le c i ν (relativeCompletedFiltration ν 𝒢) (G ∘ Z)
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) :=
    h.pullback (hT := hT) ν _ (relativeCompletedFiltration_idempotent ν 𝒢)
      (fun t => (ha t).stronglyMeasurable) hB.relativeCompleted.stronglyAdapted
      hU.relativeCompleted.stronglyAdapted (fun z => continuous_fst.comp z.2.continuous)
      (fun z => continuous_snd.comp z.2.continuous) (fun w => (G (Z w),(Z w).2))
      ((hG.comp hZ).prodMk hZ.snd) hπ ha' hZB.relativeCompleted hZU.relativeCompleted
      (fun w => continuous_fst.comp (Z w).2.continuous)
      (fun w => continuous_snd.comp (Z w).2.continuous)
      (ae_of_all _ (fun _ _ => rfl)) (ae_of_all _ (fun _ _ => rfl))
  exact ⟨G,hG,hπ,he,ha',transport p Prod.fst hp,transport f Prod.snd hf⟩

set_option maxHeartbeats 3500000 in
/-- Realize a planar weak solution on a new basis with the same initial law
and two Brownian drivers, preserving the original state and input path law. -/
theorem twoDriver_strong_realization_of_local_one_sided
    (p f : TwoDriverScalarCoefficients) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω₀))
    (X W : Ω₀ → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hind : ∀ s t, s ≤ t → Indep (ℱ s)
      (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ)
    (hlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let v : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun w => W w t-W w s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) μ)
    (hp : d.HasTwoDriverCoordinate hT.le p Prod.fst μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hf : d.HasTwoDriverCoordinate hT.le f Prod.snd μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hreg : PlanarLocalOneSidedBounds d.T p f)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t-(Z w).2 s) inferInstance) ν)
    (hZinit : IdentDistrib (fun w => X w ⟨0,le_rfl,hT.le⟩)
      (fun w => (Z w).1) μ ν)
    (hZlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let v : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun w => (Z w).2 t-(Z w).2 s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) ν)
    (hZB : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).1))
    (hZU : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).2)) :
    let Q := μ.map (fun w => (X w,W w))
    ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
      let π := fun w => (G (Z w),(Z w).2)
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      HasLaw π Q ν ∧ (jointFactorInput hT.le ∘ π) =ᵐ[ν] Z ∧
      (∀ t, Measurable[𝒢c t,relativeCompletedFiltration Q (jointFactorPathFiltration d.T) t] π) ∧
      d.HasTwoDriverCoordinate hT.le p Prod.fst ν 𝒢c (G ∘ Z)
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      d.HasTwoDriverCoordinate hT.le f Prod.snd ν 𝒢c (G ∘ Z)
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  intro Q
  let A : Ω₀ → JointFactorPaths d.T := fun w => (X w,W w)
  have hW (t) : Measurable[ℱ t] (fun w => W w t) :=
    (hB.stronglyAdapted t).measurable.prodMk (hU.stronglyAdapted t).measurable
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
  have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t => (hW t).mono (ℱ.le t) le_rfl)
  have hA : Measurable A := hXm.prodMk hWm
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  obtain ⟨hBc,hUc,hic⟩ := jointFactorPath_brownian hT.le μ ℱ X W hX hW hB hU hind
  have hp' := hp.on_joint_path_space (hT := hT) continuous_fst μ ℱ X W hX hB hU hind
    (hreg.integrable_drift hT.le p (fun _ _ _ h => h.1))
  have hf' := hf.on_joint_path_space (hT := hT) continuous_snd μ ℱ X W hX hB hU hind
    (hreg.integrable_drift hT.le f (fun _ _ _ h => h.2))
  have hQlaw (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t) :
      let v : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun z : JointFactorPaths d.T => z.2 t-z.2 s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) Q := by
    intro v
    have hm : Measurable (fun z : JointFactorPaths d.T => z.2 t-z.2 s) :=
      ((ContinuousMap.measurable_eval t).comp measurable_snd).sub
        ((ContinuousMap.measurable_eval s).comp measurable_snd)
    refine ⟨hm.aemeasurable,?_⟩
    change (μ.map A).map _ = _
    rw [Measure.map_map hm hA]
    exact (hlaw s t hst).map_eq
  have hi : IdentDistrib (fun z : JointFactorPaths d.T => z.1 ⟨0,le_rfl,hT.le⟩)
      (fun w => (Z w).1) Q ν := by
    have hm : Measurable (fun z : JointFactorPaths d.T => z.1 ⟨0,le_rfl,hT.le⟩) :=
      (ContinuousMap.measurable_eval _).comp measurable_fst
    refine ⟨hm.aemeasurable,hZinit.aemeasurable_snd,?_⟩
    change (μ.map A).map _ = _
    rw [Measure.map_map hm hA]
    exact hZinit.map_eq
  exact jointTwoDriver_realization_of_local_one_sided (hT := hT) p f Q hBc hUc hic hQlaw hp' hf'
    hreg ν 𝒢 Z hZ hZ₀ hZw hZind hi hZlaw hZB hZU

end LSV.OriginalLSVCoefficientValues
