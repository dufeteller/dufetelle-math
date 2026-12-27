/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalCouplingBrownian
import LSV.LocalizedItoRepresentatives
import Foundations.Probability.ConditionalPastFactor

/-! A single path decoder with past factors under conditional diagonalization. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

namespace LSV

/-- After diagonalization, the path decoder is measurable and its stopped
paths admit past-only factors. All source compatibility conditions follow
from adaptation to the original filtration and independent vector increments. -/
theorem canonicalCoupling_decoder_of_diagonal {E : Type*} [MeasurableSpace E]
    {T : ℝ} (hT : 0 ≤ T) (μ : Measure (VectorPath T)) [IsProbabilityMeasure μ]
    (I : VectorPath T → E × VectorPath T) (hI : Measurable I)
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace (VectorPath T)))
    (hle : planarNaturalPathFiltration T ≤ ℱ)
    (hI₀ : Measurable[ℱ ⟨0, le_rfl, hT⟩] (fun w => (I w).1))
    (hW : ∀ t, Measurable[ℱ t] (fun w => (I w).2 t))
    (hind : ∀ s t, s ≤ t → Indep (ℱ s)
      (MeasurableSpace.comap (fun w => (I w).2 t - (I w).2 s) inferInstance) μ)
    (hd : ∀ᵐ w ∂(duplicateLaw (μ.map I) (condDistrib id I μ)), w.2.1 = w.2.2) :
    ∃ G : E × VectorPath T → VectorPath T, Measurable G ∧ id =ᵐ[μ] (G ∘ I) ∧
      ∀ t : Icc (0 : ℝ) T, ∃ f : E × PastVectorPaths t → VectorPath T, Measurable f ∧
        ∀ᵐ w ∂μ, vectorPathStop t (G (I w)) = f (vectorInputPastFutureEquiv t (I w)).1 := by
  let c : ℝ → VectorPath T := fun x => ContinuousMap.const _ (x, 0)
  have hc : Function.Injective c := by
    intro x y he
    exact congrArg (fun w : VectorPath T => (w ⟨0, le_rfl, hT⟩).1) he
  let : Uncountable (VectorPath T) := hc.uncountable
  let code := PolishSpace.measurableEquivNatBoolOfNotCountable
    (not_countable_iff.mpr (inferInstance : Uncountable (VectorPath T)))
  apply disintegrated_nonanticipative_decoder μ I id hI measurable_id code hd
    (fun t => vectorInputPastFutureEquiv t) vectorPathStop (fun t => (continuous_vectorPathStop t).measurable)
  intro t
  have hp := vectorInput_past_measurable hT ℱ I hI₀ hW t
  have hx : Measurable[ℱ t] (vectorPathStop t) := by
    have hm : Measurable[MeasurableSpace.comap (planarStoppedPath t) inferInstance]
        (planarStoppedPath t) := comap_measurable _
    rw [← planarNaturalPathFiltration_eq_comap T t] at hm
    exact hm.mono (hle t) le_rfl
  have hd' := indep_vector_future_path μ ℱ (fun t w => (I w).2 t) hW hind t
    (fun w => (I w).2) (ae_of_all _ (fun _ _ => rfl))
  apply (IndepFun_iff _ _ μ).2
  intro a b ha hb
  exact (Indep_iff _ _ μ).1 hd' a b ((hp.prodMk hx).comap_le _ ha) hb

/-- Realize a decoded path on any basis with the same input law. Its input
is the prescribed one almost surely, and each completed source past pulls
back measurably to the completed target past. -/
theorem canonicalDecoder_pullback {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T) (μ : Measure (VectorPath T))
    (ν : Measure Ω) (𝒢 : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (I : VectorPath T → E × VectorPath T) (hI : Measurable I)
    (G : E × VectorPath T → VectorPath T) (hG : Measurable G)
    (hreal : id =ᵐ[μ] (G ∘ I))
    (hfac : ∀ t : Icc (0 : ℝ) T, ∃ f : E × PastVectorPaths t → VectorPath T, Measurable f ∧
        ∀ᵐ w ∂μ, vectorPathStop t (G (I w)) = f (vectorInputPastFutureEquiv t (I w)).1)
    (Z : Ω → E × VectorPath T) (hZ : Measurable Z) (hLaw : HasLaw Z (μ.map I) ν)
    (hZ₀ : Measurable[𝒢 ⟨0, le_rfl, hT⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t)) :
    let π := G ∘ Z
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration T)
    let 𝒢c := relativeCompletedFiltration ν 𝒢
    HasLaw π μ ν ∧ (I ∘ π) =ᵐ[ν] Z ∧ ∀ t, Measurable[𝒢c t, ℱ t] π := by
  intro π ℱ 𝒢c
  have hπ : Measurable π := hG.comp hZ
  have hsource : HasLaw (G ∘ I) μ μ :=
    (show HasLaw (id : VectorPath T → VectorPath T) μ μ from
      ⟨aemeasurable_id, Measure.map_id⟩).congr hreal.symm
  have hm : HasLaw G μ (μ.map I) := by
    refine ⟨hG.aemeasurable, ?_⟩
    rw [Measure.map_map hG hI]
    exact hsource.map_eq
  have hπlaw : HasLaw π μ ν := hm.comp hLaw
  have he : ∀ᵐ z ∂μ.map I, I (G z) = z := by
    apply (ae_map_iff hI.aemeasurable (measurableSet_eq_fun (hI.comp hG) measurable_id)).2
    exact hreal.mono (fun w hw => congrArg I hw.symm)
  rw [← hLaw.map_eq] at he
  refine ⟨hπlaw, ae_of_ae_map hZ.aemeasurable he, ?_⟩
  intro t
  obtain ⟨f, hf, he⟩ := hfac t
  let past := fun z : E × VectorPath T => (vectorInputPastFutureEquiv t z).1
  have hp : Measurable past := measurable_fst.comp (vectorInputPastFutureEquiv t).measurable
  have he' : ∀ᵐ z ∂μ.map I, vectorPathStop t (G z) = f (past z) :=
    (ae_map_iff hI.aemeasurable (measurableSet_eq_fun
      ((continuous_vectorPathStop t).measurable.comp hG) (hf.comp hp))).2 he
  rw [← hLaw.map_eq] at he'
  have heZ : ∀ᵐ ω ∂ν, vectorPathStop t (π ω) = f (past (Z ω)) :=
    ae_of_ae_map hZ.aemeasurable he'
  have hstop : Measurable[𝒢c t] (fun ω => vectorPathStop t (π ω)) := by
    have hcurrent := (continuous_vectorPathStop t).measurable.comp hπ
    have hadapt := hf.comp (vectorInput_past_measurable hT 𝒢 Z hZ₀ hZw t)
    intro s hs
    refine ⟨hcurrent hs, (fun ω => f (past (Z ω))) ⁻¹' s, hadapt hs, ?_⟩
    exact heZ.mono (fun ω hω => by simp only [mem_preimage, hω])
  have hraw : Measurable[𝒢c t, planarNaturalPathFiltration T t] π := by
    rw [planarNaturalPathFiltration_eq_comap]
    apply Measurable.of_comap_le
    rw [MeasurableSpace.comap_comp]
    exact hstop.comap_le
  have hbase := measurable_relativeAeSigma_pullback (𝒢c t) (planarNaturalPathFiltration T t)
    μ ν π hπ hπlaw hraw
  change Measurable[relativeCompletedFiltration ν (relativeCompletedFiltration ν 𝒢) t, ℱ t] π at hbase
  rw [relativeCompletedFiltration_idempotent] at hbase
  exact hbase

end LSV
