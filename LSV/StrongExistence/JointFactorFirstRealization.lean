/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.JointFactorFirstDecoder
import LSV.StrongExistence.SpecifiedOpenFactorComparison

/-! Strong realization of a specified law on the joint state and noise space. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The conditional coupling only compares two copies of the given price
marginal, and realizes the entire specified law on the target basis. -/
theorem jointFactorFirst_realization
    (c : FactorFirstCoefficients) (Q : Measure (JointFactorPaths d.T)) [IsProbabilityMeasure Q]
    (hB : FiniteHorizonBrownian d.T hT.le Q (jointFactorPathFiltration d.T) (fun t z => (z.2 t).1))
    (hU : FiniteHorizonBrownian d.T hT.le Q (jointFactorPathFiltration d.T) (fun t z => (z.2 t).2))
    (hind : ∀ s t, s ≤ t → Indep (jointFactorPathFiltration d.T s)
      (MeasurableSpace.comap (fun z : JointFactorPaths d.T => z.2 t-z.2 s) inferInstance) Q)
    (hlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let v : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun z : JointFactorPaths d.T => z.2 t-z.2 s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) Q)
    (hEq : d.HasSpecifiedFactorFirstEquations hT.le c Q
      (relativeCompletedFiltration Q (jointFactorPathFiltration d.T)) Prod.fst
      (fun t z => (z.2 t).1) (fun t z => (z.2 t).2))
    (hDrift : d.HasIntegrableFactorDrift hT.le c.factorDrift Q Prod.fst)
    (J : Set ℝ) (hJ : IsOpen J)
    (huniq : d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le c J)
    (hPos : ∀ᵐ z ∂Q, ∀ t, (z.1 t).2 ∈ J)
    (M : ℝ × ℝ → ℝ) (hM : Measurable M) (P : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (hPrice : ∀ t z, (c.priceB (t,z),c.priceU (t,z)) = M (t,z.1) • P (t,z))
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q)
    (hMarg : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      Q.map (fun z => (z.1 (scalarTimeClamp d.T hT.le t)).1) =
        volume.withDensity (fun x => q (t,x)))
    {p : ℝ} (hp : 1 < p)
    (hCoef : ∀ R : ℝ, 0 < R →
      ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
          ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ factorDomainCompact J R,
            ‖P (t,(x,z))‖ ≤ C ∧ ‖P (t,(y,z))‖ ≤ C ∧
            ‖P (t,(x,z)) - P (t,(y,z))‖ ≤ L * |x-y|)
    (hSob : PriceInverseRootLocalSobolev d.T M q p)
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
      d.HasSpecifiedFactorFirstEquations hT.le c ν 𝒢c (G ∘ Z)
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
  obtain ⟨hBl,hUl,hBU,hX,hY⟩ := jointFactorDuplicate_equations
    (hT := hT) c Q hB hU hind hlaw hEq
  obtain ⟨hXL,hYL⟩ := jointFactorDuplicate_projections hT.le Q
  have hmarg (π : CoupledVectorPaths (ℝ × ℝ) d.T → JointFactorPaths d.T)
      (hπ : Measurable π) (hL : HasLaw π Q R) :
      ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
        R.map (fun w => ((π w).1 (scalarTimeClamp d.T hT.le t)).1) =
          volume.withDensity (fun x => q (t,x)) := by
    filter_upwards [hMarg] with t ht
    let f := fun z : JointFactorPaths d.T => (z.1 (scalarTimeClamp d.T hT.le t)).1
    have hf : Measurable f := ((ContinuousMap.measurable_eval _).comp measurable_fst).fst
    change R.map (f ∘ π) = _
    rw [← Measure.map_map hf hπ,hL.map_eq]
    exact ht
  have hpos (π : CoupledVectorPaths (ℝ × ℝ) d.T → JointFactorPaths d.T) (hL : HasLaw π Q R) :
      ∀ᵐ w ∂R, ∀ t, ((π w).1 t).2 ∈ J := by
    apply ae_of_ae_map (p := fun z : JointFactorPaths d.T => ∀ t, (z.1 t).2 ∈ J) hL.aemeasurable
    rw [hL.map_eq]
    exact hPos
  have hXa : StronglyAdapted ℱ' (fun t w => (X w).1 t) := fun t =>
    ((ha t).comp (jointFactorDuplicate_projection_past hT.le Q t).1).stronglyMeasurable
  have hYa : StronglyAdapted ℱ' (fun t w => (Y w).1 t) := fun t =>
    ((ha t).comp (jointFactorDuplicate_projection_past hT.le Q t).2).stronglyMeasurable
  have hinit := (jointFactorDuplicate_initial hT.le Q).mono (fun _ hw => hw.1.trans hw.2.symm)
  have hdiag : ∀ᵐ w ∂R, w.2.1 = w.2.2 :=
    specified_factor_first_pathwise_unique_with_integrable_drift (hT := hT) (c := c) J hJ huniq M hM P
      hPrice q hq hp hCoef hSob R ℱ' (relativeCompletedFiltration_idempotent R _)
      (Prod.fst ∘ X) (Prod.fst ∘ Y) hXa hYa _ _ hBl hUl
      (fun w => continuous_fst.comp w.1.2.continuous) (fun w => continuous_snd.comp w.1.2.continuous)
      hBU hX hY (hDrift.pullback (hT := hT) hXL) (hDrift.pullback (hT := hT) hYL) hinit (((hpos X hXL).and (hpos Y hYL)).mono (fun _ hw t => ⟨hw.1 t,hw.2 t⟩))
      (hmarg X (by fun_prop) hXL) (hmarg Y (by fun_prop) hYL)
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
  refine ⟨G,hG,hπ,he,ha',?_⟩
  exact hEq.pullback_on_basis (hT := hT) c Q ν _ (relativeCompletedFiltration_idempotent ν 𝒢)
    ℱ Prod.fst (fun t => (ha t).stronglyMeasurable) _ _ hB.relativeCompleted.stronglyAdapted
    hU.relativeCompleted.stronglyAdapted (fun z => continuous_fst.comp z.2.continuous)
    (fun z => continuous_snd.comp z.2.continuous) _ ((hG.comp hZ).prodMk hZ.snd) hπ ha' _ _
    hZB.relativeCompleted hZU.relativeCompleted (fun w => continuous_fst.comp (Z w).2.continuous)
    (fun w => continuous_snd.comp (Z w).2.continuous)
    (ae_of_all _ (fun _ _ => rfl)) (ae_of_all _ (fun _ _ => rfl))

/-- Realize a weak solution given on any probability basis. Its state and
factor-first Brownian inputs are carried through the joint canonical law. -/
theorem HasSpecifiedFactorFirstEquations.strong_realization
    (c : FactorFirstCoefficients) {Ω₀ : Type*} [MeasurableSpace Ω₀]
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
    (hEq : d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ X
      (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hDrift : d.HasIntegrableFactorDrift hT.le c.factorDrift μ X)
    (J : Set ℝ) (hJ : IsOpen J)
    (huniq : d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le c J)
    (M : ℝ × ℝ → ℝ) (hM : Measurable M) (P : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (hPrice : ∀ t z, (c.priceB (t,z),c.priceU (t,z)) = M (t,z.1) • P (t,z))
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q)
    (hMarg : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      μ.map (fun w => (X w (scalarTimeClamp d.T hT.le t)).1) =
        volume.withDensity (fun x => q (t,x)))
    {p : ℝ} (hp : 1 < p)
    (hCoef : ∀ R : ℝ, 0 < R →
      ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
          ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ factorDomainCompact J R,
            ‖P (t,(x,z))‖ ≤ C ∧ ‖P (t,(y,z))‖ ≤ C ∧
            ‖P (t,(x,z)) - P (t,(y,z))‖ ≤ L * |x-y|)
    (hSob : PriceInverseRootLocalSobolev d.T M q p)
    (hPos : ∀ᵐ (z : JointFactorPaths d.T) ∂μ.map (fun w => (X w,W w)), ∀ t, (z.1 t).2 ∈ J)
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
      d.HasSpecifiedFactorFirstEquations hT.le c ν 𝒢c (G ∘ Z)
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
  have hE := hEq.on_joint_path_space (hT := hT) c μ ℱ X W hX hB hU hind hDrift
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
  have hQm : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      Q.map (fun z : JointFactorPaths d.T => (z.1 (scalarTimeClamp d.T hT.le t)).1) =
        volume.withDensity (fun x => q (t,x)) := by
    filter_upwards [hMarg] with t ht
    let f := fun z : JointFactorPaths d.T => (z.1 (scalarTimeClamp d.T hT.le t)).1
    have hf : Measurable f := ((ContinuousMap.measurable_eval _).comp measurable_fst).fst
    change (μ.map A).map f = _
    rw [Measure.map_map hf hA]
    exact ht
  have hi : IdentDistrib (fun z : JointFactorPaths d.T => z.1 ⟨0,le_rfl,hT.le⟩)
      (fun w => (Z w).1) Q ν := by
    have hm : Measurable (fun z : JointFactorPaths d.T => z.1 ⟨0,le_rfl,hT.le⟩) :=
      (ContinuousMap.measurable_eval _).comp measurable_fst
    refine ⟨hm.aemeasurable,hZinit.aemeasurable_snd,?_⟩
    change (μ.map A).map _ = _
    rw [Measure.map_map hm hA]
    exact hZinit.map_eq
  exact jointFactorFirst_realization (hT := hT) c Q hBc hUc hic hQlaw hE
    (hDrift.map (hT := hT) c.factorDrift_measurable measurable_fst (show HasLaw A Q μ from
      ⟨hA.aemeasurable,rfl⟩)) J hJ huniq hPos
    M hM P hPrice q hq hQm hp hCoef hSob ν 𝒢 Z hZ hZ₀ hZw hZind hi hZlaw hZB hZU

end LSV.OriginalLSVCoefficientValues
