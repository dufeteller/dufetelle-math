/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.JointFactorFirstCoupling
import LSV.StrongExistence.VectorBrownianInputLaw

/-! Reconstruction on a prescribed Brownian basis after diagonalization. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV

/-- After diagonalization a measurable decoder uses only past inputs at
each time, up to null sets. -/
theorem jointFactor_decoder {T : ℝ} (hT : 0 ≤ T)
    (Q : Measure (JointFactorPaths T)) [IsProbabilityMeasure Q]
    (hind : ∀ s t, s ≤ t → Indep (jointFactorPathFiltration T s)
      (MeasurableSpace.comap (fun z : JointFactorPaths T => z.2 t-z.2 s) inferInstance) Q)
    (hd : ∀ᵐ w ∂jointFactorDuplicate hT Q, w.2.1 = w.2.2) :
    let I := jointFactorInput hT
    ∃ G : (ℝ × ℝ) × VectorPath T → VectorPath T, Measurable G ∧
      Prod.fst =ᵐ[Q] (G ∘ I) ∧
      ∀ t : Icc (0 : ℝ) T, ∃ f : (ℝ × ℝ) × PastVectorPaths t → VectorPath T, Measurable f ∧
        ∀ᵐ z ∂Q, vectorPathStop t (G (I z)) = f (vectorInputPastFutureEquiv t (I z)).1 := by
  intro I
  let c : ℝ → VectorPath T := fun x => ContinuousMap.const _ (x,0)
  have hc : Function.Injective c := fun _ _ he =>
    congrArg (fun w : VectorPath T => (w ⟨0,le_rfl,hT⟩).1) he
  let : Uncountable (VectorPath T) := hc.uncountable
  let code := PolishSpace.measurableEquivNatBoolOfNotCountable
    (not_countable_iff.mpr (inferInstance : Uncountable (VectorPath T)))
  apply disintegrated_nonanticipative_decoder Q I Prod.fst (measurable_jointFactorInput hT)
    measurable_fst code hd vectorInputPastFutureEquiv vectorPathStop
    (fun t => (continuous_vectorPathStop t).measurable)
  intro t
  have hp := vectorInput_past_measurable hT (jointFactorPathFiltration T) I
    (jointFactor_state_eval_measurable _) jointFactor_noise_eval_measurable t
  have hi := indep_vector_future_path Q (jointFactorPathFiltration T) (fun u z => z.2 u)
    jointFactor_noise_eval_measurable hind t Prod.snd (ae_of_all _ (fun _ _ => rfl))
  apply (IndepFun_iff _ _ Q).2
  intro a b ha hb
  exact (Indep_iff _ _ Q).1 hi a b ((hp.prodMk (jointFactor_stopped_measurable t)).comap_le _ ha) hb

/-- The decoded state and the prescribed Brownian path together have the
original joint law. Their past is adapted after relative completion. -/
theorem jointFactor_decoder_pullback {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (Q : Measure (JointFactorPaths T)) (ν : Measure Ω)
    (𝒢 : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (G : (ℝ × ℝ) × VectorPath T → VectorPath T) (hG : Measurable G)
    (hreal : Prod.fst =ᵐ[Q] (G ∘ jointFactorInput hT))
    (hfac : ∀ t : Icc (0 : ℝ) T, ∃ f : (ℝ × ℝ) × PastVectorPaths t → VectorPath T,
      Measurable f ∧ ∀ᵐ z ∂Q, vectorPathStop t (G (jointFactorInput hT z)) =
        f (vectorInputPastFutureEquiv t (jointFactorInput hT z)).1)
    (Z : Ω → (ℝ × ℝ) × VectorPath T)
    (hZ : Measurable Z) (hLaw : HasLaw Z (Q.map (jointFactorInput hT)) ν)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t)) :
    let π : Ω → JointFactorPaths T := fun w => (G (Z w),(Z w).2)
    let ℱ := relativeCompletedFiltration Q (jointFactorPathFiltration T)
    let 𝒢c := relativeCompletedFiltration ν 𝒢
    HasLaw π Q ν ∧ (jointFactorInput hT ∘ π) =ᵐ[ν] Z ∧
      ∀ t, Measurable[𝒢c t,ℱ t] π := by
  intro π ℱ 𝒢c
  let I := jointFactorInput hT
  let A : (ℝ × ℝ) × VectorPath T → JointFactorPaths T := fun u => (G u,u.2)
  have hI : Measurable I := measurable_jointFactorInput hT
  have hA : Measurable A := hG.prodMk measurable_snd
  have hπ : Measurable π := hA.comp hZ
  have he : (id : JointFactorPaths T → JointFactorPaths T) =ᵐ[Q] (A ∘ I) :=
    hreal.mono (fun _ h => Prod.ext h rfl)
  have heLaw : HasLaw (A ∘ I) Q Q := HasLaw.id.congr he.symm
  have hAlaw : HasLaw A Q (Q.map I) := ⟨hA.aemeasurable,by
    rw [Measure.map_map hA hI]; exact heLaw.map_eq⟩
  have hπlaw : HasLaw π Q ν := hAlaw.comp hLaw
  have hi : ∀ᵐ u ∂Q.map I, I (A u) = u :=
    (ae_map_iff hI.aemeasurable (measurableSet_eq_fun
      (hI.comp hA) measurable_id)).2 (he.mono (fun _ h => congrArg I h.symm))
  rw [← hLaw.map_eq] at hi
  refine ⟨hπlaw,ae_of_ae_map hZ.aemeasurable hi,?_⟩
  intro t
  obtain ⟨f,hf,he⟩ := hfac t
  let past := fun z : (ℝ × ℝ) × VectorPath T => (vectorInputPastFutureEquiv t z).1
  have hp : Measurable past := measurable_fst.comp (vectorInputPastFutureEquiv t).measurable
  have he' : ∀ᵐ z ∂Q.map I, vectorPathStop t (G z) = f (past z) :=
    (ae_map_iff hI.aemeasurable (measurableSet_eq_fun
      ((continuous_vectorPathStop t).measurable.comp hG) (hf.comp hp))).2 he
  rw [← hLaw.map_eq] at he'
  have heZ : ∀ᵐ w ∂ν, vectorPathStop t (π w).1 = f (past (Z w)) :=
    ae_of_ae_map hZ.aemeasurable he'
  have hstop : Measurable[𝒢c t] (fun w => vectorPathStop t (π w).1) := by
    have hcurrent := (continuous_vectorPathStop t).measurable.comp hπ.fst
    have hadapt := hf.comp (vectorInput_past_measurable hT 𝒢 Z hZ₀ hZw t)
    intro s hs
    refine ⟨hcurrent hs,(fun w => f (past (Z w))) ⁻¹' s,hadapt hs,?_⟩
    exact heZ.mono (fun w hw => by simp only [mem_preimage,hw])
  have hl : Measurable[𝒢c t,planarNaturalPathFiltration T t] (fun w => (π w).1) := by
    rw [planarNaturalPathFiltration_eq_comap]
    apply Measurable.of_comap_le
    rw [MeasurableSpace.comap_comp]
    exact hstop.comap_le
  have hr : Measurable[𝒢c t,planarNaturalPathFiltration T t] (fun w => (π w).2) :=
    (measurable_vectorPath_natural_of_eval 𝒢 (fun w => (Z w).2) hZw t).mono
      (le_relativeCompletedFiltration ν 𝒢 t) le_rfl
  have hraw : Measurable[𝒢c t,jointFactorPathFiltration T t] π := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap π (_ ⊔ _) ≤ _
    rw [MeasurableSpace.comap_sup,MeasurableSpace.comap_comp,MeasurableSpace.comap_comp]
    exact sup_le hl.comap_le hr.comap_le
  have hbase := measurable_relativeAeSigma_pullback (𝒢c t) (jointFactorPathFiltration T t)
    Q ν π hπ hπlaw hraw
  change Measurable[relativeCompletedFiltration ν (relativeCompletedFiltration ν 𝒢) t,ℱ t] π at hbase
  rw [relativeCompletedFiltration_idempotent] at hbase
  exact hbase

end LSV
