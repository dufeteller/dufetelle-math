/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalCoupling
import LSV.FiniteHorizonBrownian

/-! The common Brownian inputs in the conditional coupling of two copies. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

namespace LSV

/-- All input information needed up to a split time is measurable in the
source filtration, from adaptation of the evaluations alone. -/
theorem vectorInput_past_measurable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {T : ℝ} (hT : 0 ≤ T) (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (I : Ω → E × VectorPath T)
    (hI₀ : Measurable[ℱ ⟨0, le_rfl, hT⟩] (fun ω => (I ω).1))
    (hW : ∀ t, Measurable[ℱ t] (fun ω => (I ω).2 t))
    (t : Icc (0 : ℝ) T) :
    Measurable[ℱ t] (fun ω => (vectorInputPastFutureEquiv t (I ω)).1) := by
  have he : Measurable[ℱ t] (fun ω => (I ω).1) := hI₀.mono (ℱ.mono t.property.1) le_rfl
  have hw : Measurable[ℱ t] (fun ω => vectorPathStop t (I ω).2) := by
    apply (@ContinuousMap.measurable_iff_eval (Icc (0 : ℝ) T) (ℝ × ℝ)
      _ _ _ _ _ _ _ _ Ω (ℱ t) (fun ω => vectorPathStop t (I ω).2)).2
    intro u
    exact (hW (min u t)).mono (ℱ.mono (min_le_right _ _)) le_rfl
  exact he.prodMk hw.subtype_mk

/-- Both coordinates of the shared noise are Brownian in the completed
joint filtration, and the vector increments are independent of that past.
The two projections carry the very same input almost surely. -/
theorem canonicalCoupling_common_brownian {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    {T : ℝ} (hT : 0 ≤ T) (μ : Measure (VectorPath T)) [IsProbabilityMeasure μ]
    (I : VectorPath T → E × VectorPath T) (hI : Measurable I)
    (hI₀ : Measurable[relativeCompletedFiltration μ (planarNaturalPathFiltration T)
      ⟨0, le_rfl, hT⟩] (fun ω => (I ω).1))
    (hB : FiniteHorizonBrownian T hT μ (relativeCompletedFiltration μ (planarNaturalPathFiltration T))
      (fun t ω => ((I ω).2 t).1))
    (hU : FiniteHorizonBrownian T hT μ (relativeCompletedFiltration μ (planarNaturalPathFiltration T))
      (fun t ω => ((I ω).2 t).2))
    (hvector : ∀ s t, s ≤ t → Indep (relativeCompletedFiltration μ (planarNaturalPathFiltration T) s)
      (MeasurableSpace.comap (fun ω => (I ω).2 t - (I ω).2 s) inferInstance) μ) :
    let R := duplicateLaw (μ.map I) (condDistrib id I μ)
    let 𝒢 := relativeCompletedFiltration R (canonicalCouplingFiltration E T)
    FiniteHorizonBrownian T hT R 𝒢 (fun t (w : CoupledVectorPaths E T) => (w.1.2 t).1) ∧
    FiniteHorizonBrownian T hT R 𝒢 (fun t (w : CoupledVectorPaths E T) => (w.1.2 t).2) ∧
    (∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => w.1.2 t - w.1.2 s) inferInstance) R) ∧
    ∀ᵐ w ∂R, I w.2.1 = w.1 ∧ I w.2.2 = w.1 := by
  intro R 𝒢
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration T)
  let : IsProbabilityMeasure (μ.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  have hW (t) : Measurable[ℱ t] (fun ω => (I ω).2 t) :=
    (hB.stronglyAdapted t).measurable.prodMk (hU.stronglyAdapted t).measurable
  have hinc (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
      Indep (𝒢 s) (MeasurableSpace.comap (fun w => w.1.2 t - w.1.2 s) inferInstance) R := by
    apply canonicalCoupling_increment_indep μ I hI ℱ hW hvector s t hst
      (vectorInput_past_measurable hT ℱ I hI₀ hW s)
    have h : Measurable[MeasurableSpace.comap (planarStoppedPath s) inferInstance]
        (planarStoppedPath s) := comap_measurable _
    rw [← planarNaturalPathFiltration_eq_comap T s] at h
    exact h.mono (le_relativeCompletedFiltration μ (planarNaturalPathFiltration T) s) le_rfl
  obtain ⟨hl, -, hs⟩ := canonical_duplicate_projections μ I hI
  have hWa (t : Icc (0 : ℝ) T) : Measurable[𝒢 t] (fun w : CoupledVectorPaths E T => w.1.2 t) := by
    have hm : Measurable[planarNaturalPathFiltration T t] (fun p : VectorPath T => p t) := by
      exact ((Filtration.stronglyAdapted_natural (u := fun t (p : VectorPath T) => p t)
        (fun v => (by fun_prop : Continuous (fun p : VectorPath T => p v)).stronglyMeasurable)) t).measurable
    have hp := hm.comp (comap_measurable (fun w : CoupledVectorPaths E T => w.1.2))
    exact hp.mono ((le_sup_of_le_right le_sup_left : _ ≤ canonicalCouplingFiltration E T t).trans
      (le_relativeCompletedFiltration R (canonicalCouplingFiltration E T) t)) le_rfl
  have hpull {f : VectorPath T → ℝ} {ν : Measure ℝ} (hf : HasLaw f ν μ) :
      HasLaw (fun w : CoupledVectorPaths E T => f w.2.1) ν R := hf.comp hl
  have hb₀ : ∀ᵐ w ∂R, (w.1.2 ⟨0, le_rfl, hT⟩).1 = 0 := by
    have he₀ := hB.zero_ae
    rw [← hl.map_eq] at he₀
    have he := ae_of_ae_map hl.aemeasurable he₀
    filter_upwards [he, hs] with w h₁ h₂
    simpa only [← h₂.1] using h₁
  have hu₀ : ∀ᵐ w ∂R, (w.1.2 ⟨0, le_rfl, hT⟩).2 = 0 := by
    have he₀ := hU.zero_ae
    rw [← hl.map_eq] at he₀
    have he := ae_of_ae_map hl.aemeasurable he₀
    filter_upwards [he, hs] with w h₁ h₂
    simpa only [← h₂.1] using h₁
  refine ⟨⟨fun t => (measurable_fst.comp (hWa t)).stronglyMeasurable,
      ae_of_all _ (fun w => continuous_fst.comp w.1.2.continuous), hb₀, ?_, ?_⟩,
    ⟨fun t => (measurable_snd.comp (hWa t)).stronglyMeasurable,
      ae_of_all _ (fun w => continuous_snd.comp w.1.2.continuous), hu₀, ?_, ?_⟩, hinc, hs⟩
  · intro s t hst
    apply (hpull (hB.increment_law s t hst)).congr
    filter_upwards [hs] with w h
    simp only [h.1]
  · intro s t hst
    exact indep_of_indep_of_le_right (hinc s t hst) (MeasurableSpace.comap_le_comap_of_eq_comp
      Prod.fst measurable_fst rfl)
  · intro s t hst
    apply (hpull (hU.increment_law s t hst)).congr
    filter_upwards [hs] with w h
    simp only [h.1]
  · intro s t hst
    exact indep_of_indep_of_le_right (hinc s t hst) (MeasurableSpace.comap_le_comap_of_eq_comp
      Prod.snd measurable_snd rfl)

/-- The joint increment law of the common input is the source increment law.
This uses equality of the entire input under a projection of the coupling. -/
theorem canonicalCoupling_common_increment_hasLaw {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E]
    {T : ℝ} (μ : Measure (VectorPath T)) [IsProbabilityMeasure μ]
    (I : VectorPath T → E × VectorPath T) (hI : Measurable I)
    (s t : Icc (0 : ℝ) T) (ν : Measure (ℝ × ℝ))
    (h : HasLaw (fun w => (I w).2 t - (I w).2 s) ν μ) :
    HasLaw (fun w : CoupledVectorPaths E T => w.1.2 t - w.1.2 s) ν
      (duplicateLaw (μ.map I) (condDistrib id I μ)) := by
  obtain ⟨hl, -, hs⟩ := canonical_duplicate_projections μ I hI
  apply (h.comp hl).congr
  filter_upwards [hs] with w hw
  change w.1.2 t - w.1.2 s = (I w.2.1).2 t - (I w.2.1).2 s
  rw [hw.1]

end LSV
