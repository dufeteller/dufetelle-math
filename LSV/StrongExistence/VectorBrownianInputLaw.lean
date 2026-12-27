/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.VectorFutureIndependence
import LSV.BrownianFiniteLaws
import LSV.ContinuousPathLaw

/-! The common law of the initial state and both Brownian inputs, as a law
on continuous paths. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LSV

private theorem vector_ordered_increments_independent
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (W : Ω → VectorPath T) (ha : ∀ t, Measurable[ℱ t] (fun ω => W ω t))
    (hind : ∀ s t, s ≤ t → Indep (ℱ s)
      (MeasurableSpace.comap (fun ω => W ω t - W ω s) inferInstance) μ)
    (n : ℕ) (τ : Fin (n+1) → Icc (0 : ℝ) T) (hτ : Monotone τ) :
    iIndepFun (fun (i : Fin n) ω => W ω (τ i.succ) - W ω (τ i.castSucc)) μ := by
  let X : Fin (n+1) → Ω → ℝ × ℝ := Fin.cases (fun ω => W ω (τ 0))
    (fun i ω => W ω (τ i.succ) - W ω (τ i.castSucc))
  have hX (i) : Measurable[ℱ (τ i)] (X i) := by
    refine Fin.cases (ha _) (fun j => ?_) i
    exact (ha _).sub ((ha _).mono (ℱ.mono (hτ (Fin.castSucc_le_succ j))) le_rfl)
  have hi := iIndepFun_of_successive_independent_past_general μ ℱ n τ hτ X hX
    (fun i => hind _ _ (hτ (Fin.castSucc_le_succ i)))
  exact hi.precomp (Fin.succ_injective n)

private theorem vector_path_process_decoder (T : ℝ) :
    ∃ decode : (Icc (0 : ℝ) T → ℝ × ℝ) → VectorPath T, Measurable decode ∧
      ∀ w : VectorPath T, decode w = w := by
  obtain ⟨R, hR, hRe⟩ := continuousPath_process_decoder T
  let decode : (Icc (0 : ℝ) T → ℝ × ℝ) → VectorPath T := fun f =>
    (R (fun t => (f t).1)).prodMk (R (fun t => (f t).2))
  have hDm : Measurable decode := ContinuousMap.measurable_iff_eval.2 (fun t =>
    ((ContinuousMap.measurable_eval t).comp (hR.comp (Measurable.of_eval (fun u =>
      measurable_fst.comp (measurable_pi_apply u))))).prodMk
    ((ContinuousMap.measurable_eval t).comp (hR.comp (Measurable.of_eval (fun u =>
      measurable_snd.comp (measurable_pi_apply u))))))
  refine ⟨decode, hDm, fun w => ?_⟩
  change (R (fun t => (ContinuousMap.fst.comp w) t)).prodMk
    (R (fun t => (ContinuousMap.snd.comp w) t)) = w
  rw [hRe (ContinuousMap.fst.comp w), hRe (ContinuousMap.snd.comp w)]
  ext t <;> rfl

private theorem vector_brownian_path_indep_initial
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (A : Ω → ℝ × ℝ) (hA : Measurable[ℱ ⟨0, le_rfl, hT⟩] A) (B : Ω → VectorPath T)
    (hBa : ∀ t, Measurable[ℱ t] (fun ω => B ω t)) (hB₀ : ∀ᵐ ω ∂μ, B ω ⟨0, le_rfl, hT⟩ = 0)
    (hBi : ∀ s t, s ≤ t → Indep (ℱ s) (MeasurableSpace.comap (fun ω => B ω t - B ω s) inferInstance) μ) :
    IndepFun A B μ := by
  obtain ⟨decode, hDm, hDe⟩ := vector_path_process_decoder T
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let embed : (Ici t₀ → ℝ × ℝ) → (Icc (0 : ℝ) T → ℝ × ℝ) :=
    fun g t => g ⟨t, show t₀ ≤ t from t.property.1⟩
  have hm : Measurable embed := Measurable.of_eval (fun t => measurable_pi_apply _)
  have hi := (indep_vector_future_process μ ℱ (fun t ω => B ω t) hBa hBi t₀ A hA).comp
    measurable_id (hDm.comp hm)
  refine hi.congr EventuallyEq.rfl ?_
  filter_upwards [hB₀] with ω hω
  change decode (fun t => B ω t - B ω t₀) = B ω
  simp only [show B ω t₀ = 0 from hω, sub_zero, hDe]

/-- The Brownian product law of each increment and independence from the
past determine the whole path law, including its initial state. The proof
also applies to two vector processes with the same increment laws. -/
theorem vector_brownian_input_identDistrib
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (𝒢 : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω'))
    (ξ : Ω → ℝ × ℝ) (ζ : Ω' → ℝ × ℝ)
    (hξ : Measurable[ℱ ⟨0, le_rfl, hT⟩] ξ) (hζ : Measurable[𝒢 ⟨0, le_rfl, hT⟩] ζ)
    (hξζ : IdentDistrib ξ ζ μ ν)
    (W : Ω → VectorPath T) (V : Ω' → VectorPath T)
    (hWa : ∀ t, Measurable[ℱ t] (fun ω => W ω t))
    (hVa : ∀ t, Measurable[𝒢 t] (fun ω => V ω t))
    (hW₀ : ∀ᵐ ω ∂μ, W ω ⟨0, le_rfl, hT⟩ = 0) (hV₀ : ∀ᵐ ω ∂ν, V ω ⟨0, le_rfl, hT⟩ = 0)
    (hWi : ∀ s t, s ≤ t → Indep (ℱ s)
      (MeasurableSpace.comap (fun ω => W ω t - W ω s) inferInstance) μ)
    (hVi : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun ω => V ω t - V ω s) inferInstance) ν)
    (hI : ∀ s t, s ≤ t → IdentDistrib (fun ω => W ω t - W ω s) (fun ω => V ω t - V ω s) μ ν) :
    IdentDistrib (fun ω => (ξ ω, W ω)) (fun ω => (ζ ω, V ω)) μ ν := by
  let : Fact (0 ≤ T) := ⟨hT⟩
  have hWm (t) := (hWa t).mono (ℱ.le t) le_rfl
  have hVm (t) := (hVa t).mono (𝒢.le t) le_rfl
  have hWp : Measurable W := ContinuousMap.measurable_iff_eval.2 hWm
  have hVp : Measurable V := ContinuousMap.measurable_iff_eval.2 hVm
  have hincr (n : ℕ) (τ : Fin (n+1) → Icc (0 : ℝ) T) (hτ : Monotone τ) :
      IdentDistrib (fun ω (i : Fin n) => W ω (τ i.succ) - W ω (τ i.castSucc))
        (fun ω (i : Fin n) => V ω (τ i.succ) - V ω (τ i.castSucc)) μ ν := by
    have hWm' (i : Fin n) : Measurable (fun ω => W ω (τ i.succ) - W ω (τ i.castSucc)) :=
      (hWm (τ i.succ)).sub (hWm (τ i.castSucc))
    have hVm' (i : Fin n) : Measurable (fun ω => V ω (τ i.succ) - V ω (τ i.castSucc)) :=
      (hVm (τ i.succ)).sub (hVm (τ i.castSucc))
    refine ⟨AEMeasurable.of_eval (fun i => (hWm' i).aemeasurable),
      AEMeasurable.of_eval (fun i => (hVm' i).aemeasurable), ?_⟩
    rw [iIndepFun.map_fun_eq_pi_map (fun i => (hWm' i).aemeasurable)
      (vector_ordered_increments_independent μ ℱ W hWa hWi n τ hτ),
      iIndepFun.map_fun_eq_pi_map (fun i => (hVm' i).aemeasurable)
      (vector_ordered_increments_independent ν 𝒢 V hVa hVi n τ hτ)]
    congr 1
    funext i
    exact (hI _ _ (hτ (Fin.castSucc_le_succ i))).map_eq
  have hfinite (I : Finset (Icc (0 : ℝ) T)) :
      IdentDistrib (fun ω => I.restrict (W ω)) (fun ω => I.restrict (V ω)) μ ν := by
    have heW := finiteIncrementsToValuesLinear_ae μ (fun t ω => W ω t) hW₀ I
    have heV := finiteIncrementsToValuesLinear_ae ν (fun t ω => V ω t) hV₀ I
    have hmW : Measurable (fun ω => I.restrict (W ω)) := Measurable.of_eval (fun i => hWm i)
    have hmV : Measurable (fun ω => I.restrict (V ω)) := Measurable.of_eval (fun i => hVm i)
    have h := (hincr I.card (finiteTimesWithBottom I) (finiteTimesWithBottom_monotone I)).comp
      (finiteIncrementsToValuesLinear I).measurable
    exact (IdentDistrib.of_ae_eq hmW.aemeasurable heW).trans
      (h.trans (IdentDistrib.of_ae_eq hmV.aemeasurable heV).symm)
  have hWVm : IdentDistrib (fun ω t => W ω t) (fun ω t => V ω t) μ ν := by
    have hw : Measurable (fun ω t => W ω t) := Measurable.of_eval hWm
    have hv : Measurable (fun ω t => V ω t) := Measurable.of_eval hVm
    refine ⟨hw.aemeasurable, hv.aemeasurable, ?_⟩
    have hp := isProjectiveLimit_map (P := μ) hw.aemeasurable
    have he (I : Finset (Icc (0 : ℝ) T)) := (hfinite I).map_eq
    simp_rw [he] at hp
    exact hp.unique (isProjectiveLimit_map hv.aemeasurable)
  obtain ⟨decode, hDm, hDe⟩ := vector_path_process_decoder T
  have hWV : IdentDistrib W V μ ν := by
    have h := hWVm.comp hDm
    have he₁ : decode ∘ (fun ω t => W ω t) = W := funext (fun ω => hDe (W ω))
    have he₂ : decode ∘ (fun ω t => V ω t) = V := funext (fun ω => hDe (V ω))
    rwa [he₁, he₂] at h
  have hAm := hξ.mono (ℱ.le _) le_rfl
  have hBm := hζ.mono (𝒢.le _) le_rfl
  refine ⟨(hAm.prodMk hWp).aemeasurable, (hBm.prodMk hVp).aemeasurable, ?_⟩
  rw [(vector_brownian_path_indep_initial hT μ ℱ ξ hξ W hWa hW₀ hWi).map_prod_eq_prod_map_map
      hAm.aemeasurable hWp.aemeasurable,
    (vector_brownian_path_indep_initial hT ν 𝒢 ζ hζ V hVa hV₀ hVi).map_prod_eq_prod_map_map
      hBm.aemeasurable hVp.aemeasurable,
    hξζ.map_eq, hWV.map_eq]

end LSV
