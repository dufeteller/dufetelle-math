/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.JointFactorFirstEquations
import LSV.StrongExistence.CanonicalCouplingDecoder

/-! Conditional duplication with the original joint law of state and noise. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV

/-- The Brownian inputs are retained as coordinates, so the state need
not determine its driving noise. -/
def jointFactorInput {T : ℝ} (hT : 0 ≤ T) (z : JointFactorPaths T) :=
  (z.1 ⟨0,le_rfl,hT⟩,z.2)

theorem measurable_jointFactorInput {T : ℝ} (hT : 0 ≤ T) :
    Measurable (jointFactorInput hT) :=
  ((ContinuousMap.measurable_eval _).comp measurable_fst).prodMk measurable_snd

noncomputable abbrev jointFactorDuplicate {T : ℝ} (hT : 0 ≤ T)
    (Q : Measure (JointFactorPaths T)) [IsFiniteMeasure Q] :=
  duplicateLaw (Q.map (jointFactorInput hT)) (condDistrib Prod.fst (jointFactorInput hT) Q)

theorem jointFactorDuplicate_projections {T : ℝ} (hT : 0 ≤ T)
    (Q : Measure (JointFactorPaths T)) [IsProbabilityMeasure Q] :
    let R := jointFactorDuplicate hT Q
    HasLaw (fun w : CoupledVectorPaths (ℝ × ℝ) T => (w.2.1,w.1.2)) Q R ∧
    HasLaw (fun w : CoupledVectorPaths (ℝ × ℝ) T => (w.2.2,w.1.2)) Q R := by
  intro R
  let I := jointFactorInput hT
  have hI := measurable_jointFactorInput hT
  let : IsProbabilityMeasure (Q.map I) := (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let J : ((ℝ × ℝ) × VectorPath T) × VectorPath T → JointFactorPaths T :=
    fun z => (z.2,z.1.2)
  have hJ : Measurable J := by fun_prop
  have hQ : Q.map (fun z : JointFactorPaths T => (I z,z.1)) =
      Q.map I ⊗ₘ condDistrib Prod.fst I Q :=
    (compProd_map_condDistrib hI.aemeasurable measurable_fst.aemeasurable).symm
  have hlaw (P : CoupledVectorPaths (ℝ × ℝ) T → ((ℝ × ℝ) × VectorPath T) × VectorPath T)
      (hp : Measurable P) (he : R.map P = Q.map I ⊗ₘ condDistrib Prod.fst I Q) :
      HasLaw (J ∘ P) Q R := by
    refine ⟨(hJ.comp hp).aemeasurable,?_⟩
    rw [← Measure.map_map hJ hp, he, ← hQ, Measure.map_map hJ (hI.prodMk measurable_fst)]
    exact Measure.map_id
  exact ⟨hlaw (fun w => (w.1,w.2.1)) (by fun_prop) (duplicate_left_map _ _),
    hlaw (fun w => (w.1,w.2.2)) (by fun_prop) (duplicate_right_map _ _)⟩

theorem jointFactorDuplicate_initial {T : ℝ} (hT : 0 ≤ T)
    (Q : Measure (JointFactorPaths T)) [IsProbabilityMeasure Q] :
    ∀ᵐ w : CoupledVectorPaths (ℝ × ℝ) T ∂jointFactorDuplicate hT Q,
      w.2.1 ⟨0,le_rfl,hT⟩ = w.1.1 ∧ w.2.2 ⟨0,le_rfl,hT⟩ = w.1.1 := by
  let I := jointFactorInput hT
  let J := fun z : JointFactorPaths T => (I z,z.1)
  have hI := measurable_jointFactorInput hT
  let : IsProbabilityMeasure (Q.map I) := (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let R := jointFactorDuplicate hT Q
  have hJ : Measurable J := hI.prodMk measurable_fst
  have hm : Q.map J = Q.map I ⊗ₘ condDistrib Prod.fst I Q :=
    (compProd_map_condDistrib hI.aemeasurable measurable_fst.aemeasurable).symm
  have hg : ∀ᵐ u ∂Q.map J, u.2 ⟨0,le_rfl,hT⟩ = u.1.1 :=
    (ae_map_iff hJ.aemeasurable (measurableSet_eq_fun
      ((ContinuousMap.measurable_eval _).comp measurable_snd) measurable_fst.fst)).2
      (ae_of_all _ (fun _ => rfl))
  rw [hm] at hg
  have hp (f : CoupledVectorPaths (ℝ × ℝ) T → VectorPath T)
      (hf : Measurable f) (he : R.map (fun w => (w.1,f w)) = Q.map I ⊗ₘ condDistrib Prod.fst I Q) :
      ∀ᵐ w ∂R, f w ⟨0,le_rfl,hT⟩ = w.1.1 := by
    rw [← he] at hg
    exact ae_of_ae_map (measurable_fst.prodMk hf).aemeasurable hg
  exact (hp _ measurable_snd.fst (duplicate_left_map _ _)).and
    (hp _ measurable_snd.snd (duplicate_right_map _ _))

theorem jointFactor_stopped_measurable {T : ℝ} (t : Icc (0 : ℝ) T) :
    Measurable[jointFactorPathFiltration T t] (fun z : JointFactorPaths T => vectorPathStop t z.1) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (planarStoppedPath t ∘ Prod.fst) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp,← planarNaturalPathFiltration_eq_comap]
  exact le_sup_left

theorem jointFactorDuplicate_increment_indep {T : ℝ} (hT : 0 ≤ T)
    (Q : Measure (JointFactorPaths T)) [IsProbabilityMeasure Q]
    (hind : ∀ s t, s ≤ t → Indep (jointFactorPathFiltration T s)
      (MeasurableSpace.comap (fun z : JointFactorPaths T => z.2 t-z.2 s) inferInstance) Q)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    let R := jointFactorDuplicate hT Q
    Indep (relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) T) s)
      (MeasurableSpace.comap (fun w : CoupledVectorPaths (ℝ × ℝ) T => w.1.2 t-w.1.2 s)
        inferInstance) R := by
  intro R
  have h := vectorPath_duplicate_future_indep_completed Q (jointFactorPathFiltration T)
    (fun u z => z.2 u) jointFactor_noise_eval_measurable hind
    (jointFactorInput hT) Prod.fst (measurable_jointFactorInput hT) measurable_fst
    (ae_of_all _ (fun _ _ => rfl)) s
    (vectorInput_past_measurable hT _ (jointFactorInput hT) (jointFactor_state_eval_measurable _)
      jointFactor_noise_eval_measurable s)
    (jointFactor_stopped_measurable s)
  refine (Indep_iff _ _ R).2 (fun a b ha hb => ?_)
  apply (Indep_iff _ _ R).1 h a b
  · exact relativeAeSigma_mono R (canonicalCouplingFiltration_le_stopped (E := ℝ × ℝ) s) a ha
  · apply MeasurableSpace.comap_le_comap_of_eq_comp (fun p : FutureVectorPaths s => p.val t)
      ((ContinuousMap.measurable_eval t).comp measurable_subtype_coe) ?_ b hb
    funext w
    change w.1.2 t - w.1.2 s = vectorPathFuture s w.1.2 t
    simp only [vectorPathFuture_apply,max_eq_left hst]

theorem jointFactorDuplicate_projection_past {T : ℝ} (hT : 0 ≤ T)
    (Q : Measure (JointFactorPaths T)) [IsProbabilityMeasure Q] (t : Icc (0 : ℝ) T) :
    let R := jointFactorDuplicate hT Q
    let ℱ := relativeCompletedFiltration Q (jointFactorPathFiltration T)
    let 𝒢 := relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) T)
    Measurable[𝒢 t,ℱ t] (fun w : CoupledVectorPaths (ℝ × ℝ) T => (w.2.1,w.1.2)) ∧
    Measurable[𝒢 t,ℱ t] (fun w : CoupledVectorPaths (ℝ × ℝ) T => (w.2.2,w.1.2)) := by
  intro R ℱ 𝒢
  obtain ⟨hl,hr⟩ := jointFactorDuplicate_projections hT Q
  constructor
  · apply measurable_relativeAeSigma_pullback (canonicalCouplingFiltration (ℝ × ℝ) T t)
      (jointFactorPathFiltration T t) Q R _ (by fun_prop) hl
    apply Measurable.of_comap_le
    change MeasurableSpace.comap _ (_ ⊔ _) ≤ _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    exact sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left))
      (le_sup_of_le_right le_sup_left)
  · apply measurable_relativeAeSigma_pullback (canonicalCouplingFiltration (ℝ × ℝ) T t)
      (jointFactorPathFiltration T t) Q R _ (by fun_prop) hr
    apply Measurable.of_comap_le
    change MeasurableSpace.comap _ (_ ⊔ _) ≤ _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    exact sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_right))
      (le_sup_of_le_right le_sup_left)

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The Brownian pair stays Brownian in the filtration of two conditionally
independent copies sharing that pair. -/
theorem jointFactorDuplicate_brownian
    (Q : Measure (JointFactorPaths d.T)) [IsProbabilityMeasure Q]
    (hB : FiniteHorizonBrownian d.T hT.le Q (jointFactorPathFiltration d.T) (fun t z => (z.2 t).1))
    (hU : FiniteHorizonBrownian d.T hT.le Q (jointFactorPathFiltration d.T) (fun t z => (z.2 t).2))
    (hind : ∀ s t, s ≤ t → Indep (jointFactorPathFiltration d.T s)
      (MeasurableSpace.comap (fun z : JointFactorPaths d.T => z.2 t-z.2 s) inferInstance) Q)
    (hlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let v : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun z : JointFactorPaths d.T => z.2 t-z.2 s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) Q) :
    let R := jointFactorDuplicate hT.le Q
    let 𝒢 := relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) d.T)
    let B := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).1
    let U := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).2
    FiniteHorizonBrownian d.T hT.le R 𝒢 B ∧ FiniteHorizonBrownian d.T hT.le R 𝒢 U ∧
    Martingale (fun t w => B t w * U t w) 𝒢 R := by
  intro R 𝒢 B U
  have hI := measurable_jointFactorInput (T := d.T) hT.le
  let : IsProbabilityMeasure (Q.map (jointFactorInput hT.le)) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := by unfold R jointFactorDuplicate duplicateLaw; infer_instance
  obtain ⟨hl,_⟩ := jointFactorDuplicate_projections hT.le Q
  have hinc := jointFactorDuplicate_increment_indep hT.le Q hind
  have hWa (t : Icc (0 : ℝ) d.T) : Measurable[𝒢 t]
      (fun w : CoupledVectorPaths (ℝ × ℝ) d.T => w.1.2 t) :=
    ((jointFactor_noise_eval_measurable t).mono
      (le_relativeCompletedFiltration Q _ t) le_rfl).comp
      (jointFactorDuplicate_projection_past hT.le Q t).1
  have hzero (e : ℝ × ℝ → ℝ)
      (he : ∀ᵐ z : JointFactorPaths d.T ∂Q, e (z.2 ⟨0,le_rfl,hT.le⟩) = 0) :
      ∀ᵐ w : CoupledVectorPaths (ℝ × ℝ) d.T ∂R, e (w.1.2 ⟨0,le_rfl,hT.le⟩) = 0 := by
    rw [← hl.map_eq] at he
    exact ae_of_ae_map hl.aemeasurable he
  have hBc (w) : Continuous (B · w) := continuous_fst.comp w.1.2.continuous
  have hUc (w) : Continuous (U · w) := continuous_snd.comp w.1.2.continuous
  have hB' : FiniteHorizonBrownian d.T hT.le R 𝒢 B :=
    ⟨fun t => (hWa t).fst.stronglyMeasurable,ae_of_all _ hBc,hzero Prod.fst hB.zero_ae,
      fun s t hst => (hB.increment_law s t hst).comp hl,
      fun s t hst => indep_of_indep_of_le_right (hinc s t hst)
        (MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl)⟩
  have hU' : FiniteHorizonBrownian d.T hT.le R 𝒢 U :=
    ⟨fun t => (hWa t).snd.stronglyMeasurable,ae_of_all _ hUc,hzero Prod.snd hU.zero_ae,
      fun s t hst => (hU.increment_law s t hst).comp hl,
      fun s t hst => indep_of_indep_of_le_right (hinc s t hst)
        (MeasurableSpace.comap_le_comap_of_eq_comp Prod.snd measurable_snd rfl)⟩
  have hBU : Martingale (fun t w => B t w * U t w) 𝒢 R :=
    brownian_product_martingale_of_vector_increments R 𝒢 B U hB' hU'
      (fun s t hst => ⟨hinc s t hst,(hlaw s t hst).comp hl⟩)
  exact ⟨hB',hU',hBU⟩

/-- Each conditionally independent draw solves the original equation and
has the original joint law with the inputs. -/
theorem jointFactorDuplicate_equations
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
      (fun t z => (z.2 t).1) (fun t z => (z.2 t).2)) :
    let R := jointFactorDuplicate hT.le Q
    let 𝒢 := relativeCompletedFiltration R (canonicalCouplingFiltration (ℝ × ℝ) d.T)
    let B := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).1
    let U := fun t (w : CoupledVectorPaths (ℝ × ℝ) d.T) => (w.1.2 t).2
    FiniteHorizonBrownian d.T hT.le R 𝒢 B ∧ FiniteHorizonBrownian d.T hT.le R 𝒢 U ∧
    Martingale (fun t w => B t w * U t w) 𝒢 R ∧
    d.HasSpecifiedFactorFirstEquations hT.le c R 𝒢 (fun w => w.2.1) B U ∧
    d.HasSpecifiedFactorFirstEquations hT.le c R 𝒢 (fun w => w.2.2) B U := by
  intro R 𝒢 B U
  have hI := measurable_jointFactorInput (T := d.T) hT.le
  let : IsProbabilityMeasure (Q.map (jointFactorInput hT.le)) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure R := by unfold R jointFactorDuplicate duplicateLaw; infer_instance
  let ℱ := relativeCompletedFiltration Q (jointFactorPathFiltration d.T)
  obtain ⟨hl,hr⟩ := jointFactorDuplicate_projections hT.le Q
  obtain ⟨hB',hU',hBU⟩ := jointFactorDuplicate_brownian (hT := hT) Q hB hU hind hlaw
  have hBc (w) : Continuous (B · w) := continuous_fst.comp w.1.2.continuous
  have hUc (w) : Continuous (U · w) := continuous_snd.comp w.1.2.continuous
  have hXa : StronglyAdapted ℱ (fun t (z : JointFactorPaths d.T) => z.1 t) := fun t =>
    ((jointFactor_state_eval_measurable t).mono
      (le_relativeCompletedFiltration Q _ t) le_rfl).stronglyMeasurable
  have hcopy (π : CoupledVectorPaths (ℝ × ℝ) d.T → JointFactorPaths d.T)
      (hπ : Measurable π) (hLaw : HasLaw π Q R) (ha : ∀ t, Measurable[𝒢 t,ℱ t] π)
      (he : ∀ w, (π w).2 = w.1.2) :
      d.HasSpecifiedFactorFirstEquations hT.le c R 𝒢 (Prod.fst ∘ π) B U :=
    hEq.pullback_on_basis (hT := hT) c Q R 𝒢 (relativeCompletedFiltration_idempotent R _)
      ℱ Prod.fst hXa _ _ hB.relativeCompleted.stronglyAdapted hU.relativeCompleted.stronglyAdapted
      (fun z => continuous_fst.comp z.2.continuous) (fun z => continuous_snd.comp z.2.continuous)
      π hπ hLaw ha B U hB' hU' hBc hUc
      (ae_of_all _ (fun w t => by simp [B,he w])) (ae_of_all _ (fun w t => by simp [U,he w]))
  exact ⟨hB',hU',hBU,
    hcopy (fun w => (w.2.1,w.1.2)) (by fun_prop) hl (fun t => (jointFactorDuplicate_projection_past hT.le Q t).1) (fun _ => rfl),
    hcopy (fun w => (w.2.2,w.1.2)) (by fun_prop) hr (fun t => (jointFactorDuplicate_projection_past hT.le Q t).2) (fun _ => rfl)⟩

end OriginalLSVCoefficientValues
end LSV
