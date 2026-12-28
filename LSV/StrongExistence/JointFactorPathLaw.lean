/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalCouplingBrownian
import DufetelleMath.Probability.BrownianFiltrationCompletion

/-! The canonical space of a solution and its driving Brownian pair. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace LSV

/-- State and input paths on the same canonical space. -/
abbrev JointFactorPaths (T : ℝ) := VectorPath T × VectorPath T

/-- The state and input are observed together up to each time. -/
def jointFactorPathFiltration (T : ℝ) :
    Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace (JointFactorPaths T)) where
  seq t := (planarNaturalPathFiltration T t).comap Prod.fst ⊔
    (planarNaturalPathFiltration T t).comap Prod.snd
  mono' _s _t h :=
    sup_le_sup (MeasurableSpace.comap_mono (Filtration.mono _ h))
      (MeasurableSpace.comap_mono (Filtration.mono _ h))
  le' t := sup_le
    ((MeasurableSpace.comap_mono ((planarNaturalPathFiltration T).le t)).trans measurable_fst.comap_le)
    ((MeasurableSpace.comap_mono ((planarNaturalPathFiltration T).le t)).trans measurable_snd.comap_le)

/-- Adaptation of coordinate evaluations gives adaptation of the full
stopped path in its natural filtration. -/
theorem measurable_vectorPath_natural_of_eval
    {T : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath T) (hX : ∀ t, Measurable[ℱ t] (fun ξ => X ξ t))
    (t : Icc (0 : ℝ) T) :
    Measurable[ℱ t, planarNaturalPathFiltration T t] X := by
  rw [planarNaturalPathFiltration_eq_comap]
  apply Measurable.of_comap_le
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply (@ContinuousMap.measurable_iff_eval (Icc (0 : ℝ) T) (ℝ × ℝ)
    _ _ _ _ _ _ _ _ Ω (ℱ t) (fun ξ => planarStoppedPath t (X ξ))).2
  intro u
  simpa only [planarStoppedPath_apply] using
    (hX (min u t)).mono (ℱ.mono (min_le_right _ _)) le_rfl

theorem jointFactorPath_measurable_past
    {T : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → VectorPath T)
    (hX : ∀ t, Measurable[ℱ t] (fun ξ => X ξ t))
    (hW : ∀ t, Measurable[ℱ t] (fun ξ => W ξ t)) (t : Icc (0 : ℝ) T) :
    Measurable[ℱ t, jointFactorPathFiltration T t] (fun ξ => (X ξ,W ξ)) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (fun ξ : Ω => (X ξ,W ξ)) (_ ⊔ _) ≤ ℱ t
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  exact sup_le (measurable_vectorPath_natural_of_eval ℱ X hX t).comap_le
    (measurable_vectorPath_natural_of_eval ℱ W hW t).comap_le

theorem jointFactor_state_eval_measurable {T : ℝ} (t : Icc (0 : ℝ) T) :
    Measurable[jointFactorPathFiltration T t] (fun z : JointFactorPaths T => z.1 t) := by
  have hh : Measurable[planarNaturalPathFiltration T t] (fun p : VectorPath T => p t) :=
    ((Filtration.stronglyAdapted_natural (u := fun t (p : VectorPath T) => p t)
      (fun v => (by fun_prop : Continuous (fun p : VectorPath T => p v)).stronglyMeasurable)) t).measurable
  exact (hh.comp (comap_measurable Prod.fst)).mono le_sup_left le_rfl

theorem jointFactor_noise_eval_measurable {T : ℝ} (t : Icc (0 : ℝ) T) :
    Measurable[jointFactorPathFiltration T t] (fun z : JointFactorPaths T => z.2 t) := by
  have hh : Measurable[planarNaturalPathFiltration T t] (fun p : VectorPath T => p t) :=
    ((Filtration.stronglyAdapted_natural (u := fun t (p : VectorPath T) => p t)
      (fun v => (by fun_prop : Continuous (fun p : VectorPath T => p v)).stronglyMeasurable)) t).measurable
  exact (hh.comp (comap_measurable Prod.snd)).mono le_sup_right le_rfl

/-- Independence descends to two smaller sigma-algebras on the image
of a joint coordinate map. -/
theorem indep_map_of_adapted {Ω Ω' E : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ' : MeasurableSpace Ω'] [mE : MeasurableSpace E]
    (μ : Measure Ω) (Z : Ω → Ω') (hZ : Measurable[mΩ,mΩ'] Z)
    (F : MeasurableSpace Ω) (F' : MeasurableSpace Ω') (hF' : F' ≤ mΩ')
    (hF : Measurable[F,F'] Z) (V : Ω' → E) (hV : Measurable[mΩ',mE] V)
    (h : Indep F (MeasurableSpace.comap (V ∘ Z) mE) μ) :
    Indep F' (MeasurableSpace.comap V mE) (@Measure.map Ω Ω' mΩ mΩ' Z μ) := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace Ω' := mΩ'
  refine (Indep_iff _ _ _).mpr (fun s t hs ht => ?_)
  have hs' : @MeasurableSet Ω' mΩ' s := hF' s hs
  have ht' : @MeasurableSet Ω' mΩ' t := hV.comap_le t ht
  rw [Measure.map_apply hZ (hs'.inter ht'),Measure.map_apply hZ hs',
    Measure.map_apply hZ ht',preimage_inter]
  exact (Indep_iff _ _ _).mp h _ _ (hF hs) (by
    rw [← MeasurableSpace.comap_comp]
    exact comap_measurable Z ht)

theorem FiniteHorizonBrownian.relativeCompleted
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {hT : 0 ≤ T} {μ : Measure Ω}
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) T → Ω → ℝ} (hW : FiniteHorizonBrownian T hT μ ℱ W) :
    FiniteHorizonBrownian T hT μ (relativeCompletedFiltration μ ℱ) W :=
  hW.relativeCompleted_core

/-- Preserve the Brownian increment laws and past independence on the
joint state-input path space. The statement applies to degenerate factors. -/
theorem jointFactorPath_brownian
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T) (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → VectorPath T)
    (hX : ∀ t, Measurable[ℱ t] (fun ξ => X ξ t))
    (hW : ∀ t, Measurable[ℱ t] (fun ξ => W ξ t))
    (hB : FiniteHorizonBrownian T hT μ ℱ (fun t ξ => (W ξ t).1))
    (hU : FiniteHorizonBrownian T hT μ ℱ (fun t ξ => (W ξ t).2))
    (hind : ∀ s t, s ≤ t → Indep (ℱ s)
      (MeasurableSpace.comap (fun ξ => W ξ t-W ξ s) inferInstance) μ) :
    let Q := μ.map (fun ξ => (X ξ,W ξ))
    let 𝒢 := jointFactorPathFiltration T
    FiniteHorizonBrownian T hT Q 𝒢 (fun t (z : JointFactorPaths T) => (z.2 t).1) ∧
    FiniteHorizonBrownian T hT Q 𝒢 (fun t (z : JointFactorPaths T) => (z.2 t).2) ∧
    ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun z : JointFactorPaths T => z.2 t-z.2 s) inferInstance) Q := by
  intro Q 𝒢
  let Z := fun ξ => (X ξ,W ξ)
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
  have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t => (hW t).mono (ℱ.le t) le_rfl)
  have hZm : Measurable Z := hXm.prodMk hWm
  have hi {E : Type} [MeasurableSpace E]
      (V : JointFactorPaths T → E) (hV : Measurable V) (s : Icc (0 : ℝ) T)
      (h : Indep (ℱ s) (MeasurableSpace.comap (V ∘ Z) inferInstance) μ) :
      Indep (𝒢 s) (MeasurableSpace.comap V inferInstance) Q :=
    indep_map_of_adapted μ Z hZm _ _
      ((jointFactorPathFiltration T).le s) (jointFactorPath_measurable_past ℱ X W hX hW s) V hV h
  have he (f : JointFactorPaths T → ℝ) (hf : Measurable f) {m : Measure ℝ}
      (hl : HasLaw (f ∘ Z) m μ) : HasLaw f m Q := ⟨hf.aemeasurable,by
        change Measure.map f (Measure.map Z μ) = m
        rw [Measure.map_map hf hZm]
        exact hl.map_eq⟩
  have hm (t : Icc (0 : ℝ) T) : Measurable (fun z : JointFactorPaths T => z.2 t) :=
    (jointFactor_noise_eval_measurable t).mono ((jointFactorPathFiltration T).le t) le_rfl
  refine ⟨⟨fun t => (measurable_fst.comp (jointFactor_noise_eval_measurable t)).stronglyMeasurable,
      ae_of_all _ (fun z => continuous_fst.comp z.2.continuous),?_,?_,?_⟩,
    ⟨fun t => (measurable_snd.comp (jointFactor_noise_eval_measurable t)).stronglyMeasurable,
      ae_of_all _ (fun z => continuous_snd.comp z.2.continuous),?_,?_,?_⟩,?_⟩
  · exact (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun
      (measurable_fst.comp (hm _)) measurable_const)).2 hB.zero_ae
  · exact fun s t hst => he _ ((measurable_fst.comp (hm t)).sub (measurable_fst.comp (hm s)))
      (hB.increment_law s t hst)
  · exact fun s t hst => hi _ ((measurable_fst.comp (hm t)).sub (measurable_fst.comp (hm s)))
      s (hB.increment_indep s t hst)
  · exact (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun
      (measurable_snd.comp (hm _)) measurable_const)).2 hU.zero_ae
  · exact fun s t hst => he _ ((measurable_snd.comp (hm t)).sub (measurable_snd.comp (hm s)))
      (hU.increment_law s t hst)
  · exact fun s t hst => hi _ ((measurable_snd.comp (hm t)).sub (measurable_snd.comp (hm s)))
      s (hU.increment_indep s t hst)
  · exact fun s t hst => hi _ ((hm t).sub (hm s)) s (hind s t hst)

end LSV
