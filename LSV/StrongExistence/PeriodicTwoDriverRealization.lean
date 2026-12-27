/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicTwoDriverEquation

/-! Strong realization and fixed-coefficient comparison on the rectangular
torus, by adapted lifting and projection. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

noncomputable section

namespace LSV

/-- Borel representative of a torus point in the fundamental rectangle. -/
def rectangularTorusRepresentative (Lx Ly : ℝ) [Fact (0 < Lx)] [Fact (0 < Ly)]
    (z : AddCircle Lx × AddCircle Ly) : ℝ × ℝ :=
  ((AddCircle.equivIco Lx 0 z.1).val,(AddCircle.equivIco Ly 0 z.2).val)

theorem rectangularTorusRepresentative_measurable (Lx Ly : ℝ) [Fact (0 < Lx)] [Fact (0 < Ly)] :
    Measurable (rectangularTorusRepresentative Lx Ly) :=
  (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco Lx 0).measurable.comp measurable_fst)).prodMk
    (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco Ly 0).measurable.comp measurable_snd))

theorem rectangularTorusPoint_representative {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (z : AddCircle Lx × AddCircle Ly) :
    rectangularTorusPoint Lx Ly (rectangularTorusRepresentative Lx Ly z) = z :=
  Prod.ext AddCircle.coe_equivIco AddCircle.coe_equivIco

theorem rectangularTorusRepresentative_point {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (z : ℝ × ℝ) (hx : z.1 ∈ Ico 0 Lx) (hy : z.2 ∈ Ico 0 Ly) :
    rectangularTorusRepresentative Lx Ly (rectangularTorusPoint Lx Ly z) = z := by
  exact Prod.ext (AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using hx))
    (AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using hy))

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]

/-- The adapted lift starts at the canonical representative, and satisfies
the lifted coordinate equations on the original stochastic basis. -/
theorem exists_planar_lift_of_torus_equations
    (p f : TorusTwoDriverCoefficients Lx Ly) (hreg : PlanarLocalOneSidedBounds d.T p.lift f.lift)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly))
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (U V : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hXp : d.HasTorusTwoDriverCoordinate hT.le p Prod.fst μ ℱ X U V)
    (hXf : d.HasTorusTwoDriverCoordinate hT.le f Prod.snd μ ℱ X U V) :
    ∃ P : Ω → VectorPath d.T, (∀ t, Measurable[ℱ t] (fun w => P w t)) ∧
      (∀ w, torusPathProjection Lx Ly (P w) = X w) ∧
      (∀ w, P w ⟨0,le_rfl,hT.le⟩ = rectangularTorusRepresentative Lx Ly (X w ⟨0,le_rfl,hT.le⟩)) ∧
      d.HasTwoDriverCoordinate hT.le p.lift Prod.fst μ ℱ P U V ∧
      d.HasTwoDriverCoordinate hT.le f.lift Prod.snd μ ℱ P U V := by
  obtain ⟨P,hP,hπ⟩ := exists_adapted_torusPathLift hT ℱ X hX
  have hp := hXp.to_planar_lift (hT := hT) p Prod.fst Prod.fst continuous_fst (fun _ => rfl)
    P (fun w => (hπ w).1) (hreg.integrable_drift hT.le p.lift (fun _ _ _ h => h.1))
  have hf := hXf.to_planar_lift (hT := hT) f Prod.snd Prod.snd continuous_snd (fun _ => rfl)
    P (fun w => (hπ w).1) (hreg.integrable_drift hT.le f.lift (fun _ _ _ h => h.2))
  refine ⟨P,hP,fun w => (hπ w).1,?_,hp,hf⟩
  intro w
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have he := congrArg (fun z : C(Icc (0 : ℝ) d.T,AddCircle Lx × AddCircle Ly) => z t₀) (hπ w).1
  change rectangularTorusPoint Lx Ly (P w t₀) = X w t₀ at he
  rw [← he]
  exact (rectangularTorusRepresentative_point _ (hπ w).2.1 (hπ w).2.2).symm

set_option maxHeartbeats 4200000 in
/-- Fixed-coefficient strong realization on the torus, preserving the
torus state law and its prescribed initial state. -/
theorem periodic_twoDriver_strong_realization
    (p f : TorusTwoDriverCoefficients Lx Ly) (hreg : PlanarLocalOneSidedBounds d.T p.lift f.lift)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω₀))
    (X : Ω₀ → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)) (W : Ω₀ → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hV : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
        HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ)
    (hXp : d.HasTorusTwoDriverCoordinate hT.le p Prod.fst μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hXf : d.HasTorusTwoDriverCoordinate hT.le f Prod.snd μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (AddCircle Lx × AddCircle Ly) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZinit : IdentDistrib (fun w => X w ⟨0,le_rfl,hT.le⟩) (fun w => (Z w).1) μ ν)
    (hZinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (𝒢 s) (MeasurableSpace.comap (fun w => (Z w).2 t-(Z w).2 s) inferInstance) ν ∧
        HasLaw (fun w => (Z w).2 t-(Z w).2 s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hZU : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).1))
    (hZV : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).2)) :
    ∃ G : (AddCircle Lx × AddCircle Ly) × VectorPath d.T →
        C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly), Measurable G ∧
      let Y := G ∘ Z
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      IdentDistrib X Y μ ν ∧ (∀ᵐ w ∂ν, Y w ⟨0,le_rfl,hT.le⟩ = (Z w).1) ∧
      (∀ t, Measurable[𝒢c t] (fun w => Y w t)) ∧
      d.HasTorusTwoDriverCoordinate hT.le p Prod.fst ν 𝒢c Y
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      d.HasTorusTwoDriverCoordinate hT.le f Prod.snd ν 𝒢c Y
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) := by
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let proj := torusPathProjection (T := d.T) Lx Ly
  let rep := rectangularTorusRepresentative Lx Ly
  let B := fun z : (AddCircle Lx × AddCircle Ly) × VectorPath d.T => (rep z.1,z.2)
  let Z' := B ∘ Z
  have hrep := rectangularTorusRepresentative_measurable Lx Ly
  have hB : Measurable B := (hrep.comp measurable_fst).prodMk measurable_snd
  obtain ⟨P,hP,hπ,hP₀,hp,hf⟩ := d.exists_planar_lift_of_torus_equations (hT := hT)
    p f hreg μ ℱ X hX _ _ hXp hXf
  have hi : IdentDistrib (fun w => P w t₀) (fun w => (Z' w).1) μ ν := by
    have h := hZinit.comp hrep
    exact (IdentDistrib.of_ae_eq h.aemeasurable_fst (ae_of_all _ (fun w => (hP₀ w).symm))).symm.trans h
  obtain ⟨D,hDm,hDlaw,hDi,hDpast,hDp,hDf⟩ := d.twoDriver_strong_realization_of_local_one_sided
    (hT := hT) p.lift f.lift μ ℱ P W hP hU hV (fun s t hst => (hinc s t hst).1)
    (fun s t hst => (hinc s t hst).2) hp hf hreg ν 𝒢 Z' (hB.comp hZ) (hrep.comp hZ₀) hZw
    (fun s t hst => (hZinc s t hst).1) hi (fun s t hst => (hZinc s t hst).2) hZU hZV
  let G := proj ∘ D ∘ B
  have hproj := torusPathProjection_measurable (T := d.T) Lx Ly
  have hPm : Measurable P := ContinuousMap.measurable_iff_eval.2 (fun t => (hP t).mono (ℱ.le t) le_rfl)
  have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t =>
    ((hU.stronglyAdapted t).mono (ℱ.le t)).measurable.prodMk (((hV.stronglyAdapted t).mono (ℱ.le t)).measurable))
  have hdZ : Measurable (D ∘ Z') := hDm.comp (hB.comp hZ)
  have hla : IdentDistrib P (D ∘ Z') μ ν := by
    refine ⟨hPm.aemeasurable,hdZ.aemeasurable,?_⟩
    have hh := congrArg (Measure.map (Prod.fst : JointFactorPaths d.T → VectorPath d.T)) hDlaw.map_eq
    calc
      _ = (μ.map (fun w => (P w,W w))).map Prod.fst := (Measure.map_map measurable_fst (hPm.prodMk hWm)).symm
      _ = (ν.map (fun w => (D (Z' w),(Z w).2))).map Prod.fst := hh.symm
      _ = _ := Measure.map_map measurable_fst (hdZ.prodMk hZ.snd)
  have hY₀ : ∀ᵐ w ∂ν, G (Z w) t₀ = (Z w).1 := by
    filter_upwards [hDi] with w hw
    have he : D (Z' w) t₀ = rep (Z w).1 := congrArg Prod.fst hw
    change rectangularTorusPoint Lx Ly (D (Z' w) t₀) = _
    rw [he,rectangularTorusPoint_representative]
  refine ⟨G,hproj.comp (hDm.comp hB),?_,hY₀,?_,?_,?_⟩
  · have hh := hla.comp hproj
    exact (IdentDistrib.of_ae_eq hh.aemeasurable_fst (ae_of_all _ hπ)).symm.trans hh
  · intro t
    have hd := ((jointFactor_state_eval_measurable t).mono (le_relativeCompletedFiltration _ _ t) le_rfl).comp
      (hDpast t)
    exact (rectangularTorusPoint_continuous Lx Ly).measurable.comp hd
  · exact hDp.to_torus (hT := hT) p Prod.fst Prod.fst (fun _ => rfl)
  · exact hDf.to_torus (hT := hT) f Prod.snd Prod.snd (fun _ => rfl)

/-- Two torus solutions with the same initial state and Brownian drivers
have indistinguishable paths. -/
theorem periodic_twoDriver_pathwise_uniqueness
    (p f : TorusTwoDriverCoefficients Lx Ly) (hreg : PlanarLocalOneSidedBounds d.T p.lift f.lift)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X Y : Ω → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)) (W : Ω → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t)) (hY : ∀ t, Measurable[ℱ t] (fun w => Y w t))
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hV : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
        HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ)
    (hXp : d.HasTorusTwoDriverCoordinate hT.le p Prod.fst μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hXf : d.HasTorusTwoDriverCoordinate hT.le f Prod.snd μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hYp : d.HasTorusTwoDriverCoordinate hT.le p Prod.fst μ ℱ Y (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hYf : d.HasTorusTwoDriverCoordinate hT.le f Prod.snd μ ℱ Y (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hinit : ∀ᵐ w ∂μ, X w ⟨0,le_rfl,hT.le⟩ = Y w ⟨0,le_rfl,hT.le⟩) :
    X =ᵐ[μ] Y := by
  obtain ⟨P,hP,hPX,hP₀,hp,hf⟩ := d.exists_planar_lift_of_torus_equations (hT := hT)
    p f hreg μ ℱ X hX _ _ hXp hXf
  obtain ⟨Q,hQ,hQY,hQ₀,hq,hg⟩ := d.exists_planar_lift_of_torus_equations (hT := hT)
    p f hreg μ ℱ Y hY _ _ hYp hYf
  have hcU (w : Ω) : Continuous (fun t => (W w t).1) := continuous_fst.comp (W w).continuous
  have hcV (w : Ω) : Continuous (fun t => (W w t).2) := continuous_snd.comp (W w).continuous
  have hUV := brownian_product_martingale_of_vector_increments μ ℱ
    (fun t w => (W w t).1) (fun t w => (W w t).2) hU hV hinc
  have hPa : StronglyAdapted ℱ (fun t w => P w t) := fun t => (hP t).stronglyMeasurable
  have hQa : StronglyAdapted ℱ (fun t w => Q w t) := fun t => (hQ t).stronglyMeasurable
  have he := planar_pathwise_unique_of_local_one_sided (hT := hT)
    (relativeCompletedFiltration_idempotent μ ℱ) p.lift f.lift hreg P Q
    (fun t => (hPa t).mono (le_relativeCompletedFiltration μ ℱ t))
    (fun t => (hQa t).mono (le_relativeCompletedFiltration μ ℱ t))
    _ _ hU.relativeCompleted hV.relativeCompleted hcU hcV
    (martingale_relativeCompleted_of_isFiniteMeasure μ ℱ _ hUV)
    (hp.relativeCompleted (hT := hT) hPa hU hV hcU hcV)
    (hq.relativeCompleted (hT := hT) hQa hU hV hcU hcV)
    (hf.relativeCompleted (hT := hT) hPa hU hV hcU hcV)
    (hg.relativeCompleted (hT := hT) hQa hU hV hcU hcV)
    (hinit.mono (fun w hw => by rw [hP₀ w,hQ₀ w,hw]))
  exact he.mono (fun w hw => (hPX w).symm.trans ((congrArg (torusPathProjection Lx Ly) hw).trans (hQY w)))

/-- The frozen torus coefficients and the initial law determine the path law
across distinct Brownian bases. -/
theorem periodic_twoDriver_uniqueness_in_law
    (p f : TorusTwoDriverCoefficients Lx Ly) (hreg : PlanarLocalOneSidedBounds d.T p.lift f.lift)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ℱ' : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω'))
    (X : Ω → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)) (W : Ω → VectorPath d.T)
    (Y : Ω' → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)) (V : Ω' → VectorPath d.T)
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t)) (hY : ∀ t, Measurable[ℱ' t] (fun w => Y w t))
    (hW₁ : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hW₂ : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hV₁ : FiniteHorizonBrownian d.T hT.le ν ℱ' (fun t w => (V w t).1))
    (hV₂ : FiniteHorizonBrownian d.T hT.le ν ℱ' (fun t w => (V w t).2))
    (hWinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
        HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ)
    (hVinc : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ' s) (MeasurableSpace.comap (fun w => V w t-V w s) inferInstance) ν ∧
        HasLaw (fun w => V w t-V w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hXp : d.HasTorusTwoDriverCoordinate hT.le p Prod.fst μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hXf : d.HasTorusTwoDriverCoordinate hT.le f Prod.snd μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hYp : d.HasTorusTwoDriverCoordinate hT.le p Prod.fst ν ℱ' Y (fun t w => (V w t).1) (fun t w => (V w t).2))
    (hYf : d.HasTorusTwoDriverCoordinate hT.le f Prod.snd ν ℱ' Y (fun t w => (V w t).1) (fun t w => (V w t).2))
    (hinit : IdentDistrib (fun w => X w ⟨0,le_rfl,hT.le⟩) (fun w => Y w ⟨0,le_rfl,hT.le⟩) μ ν) :
    IdentDistrib X Y μ ν := by
  obtain ⟨P,hP,hPX,hP₀,hp,hf⟩ := d.exists_planar_lift_of_torus_equations (hT := hT)
    p f hreg μ ℱ X hX _ _ hXp hXf
  obtain ⟨Q,hQ,hQY,hQ₀,hq,hg⟩ := d.exists_planar_lift_of_torus_equations (hT := hT)
    p f hreg ν ℱ' Y hY _ _ hYp hYf
  have hi := hinit.comp (rectangularTorusRepresentative_measurable Lx Ly)
  have he₀ := (IdentDistrib.of_ae_eq hi.aemeasurable_fst (ae_of_all _ (fun w => (hP₀ w).symm))).symm.trans
    (hi.trans (IdentDistrib.of_ae_eq hi.aemeasurable_snd (ae_of_all _ (fun w => (hQ₀ w).symm))))
  have he := d.twoDriver_path_law_unique_of_local_one_sided (hT := hT) p.lift f.lift hreg μ ν ℱ ℱ'
    P W Q V hP hQ hW₁ hW₂ hV₁ hV₂ hWinc hVinc hp hf hq hg he₀
  have hh := he.comp (torusPathProjection_measurable Lx Ly)
  exact (IdentDistrib.of_ae_eq hh.aemeasurable_fst (ae_of_all _ hPX)).symm.trans
    (hh.trans (IdentDistrib.of_ae_eq hh.aemeasurable_snd (ae_of_all _ hQY)))

end OriginalLSVCoefficientValues
end LSV
