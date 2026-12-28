/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.BimeasureRatCDF
import Foundations.MeasureTheory.BimeasureKernel
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Disintegration of finite event laws with a standard Borel target. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

private theorem monotone_eventDensities (ν : ℚ → Measure α)
    (hd : ∀ q, ν q ≤ μ) (hm : Monotone ν) :
    ∃ f : α → ℚ → ℝ, Measurable f ∧ (∀ a q, f a q ∈ Icc (0:ℝ) 1) ∧
      (∀ a, Monotone (f a)) ∧ ∀ A : Set α, ∀ q : ℚ, (∫ a in A, f a q ∂μ) = (ν q).real A := by
  let g (a : α) (q : ℚ) := ((ν q).rnDeriv μ a).toReal
  have hg : Measurable g := Measurable.of_eval fun q =>
    ((ν q).measurable_rnDeriv μ).ennreal_toReal
  have hf (q : ℚ) : IsFiniteMeasure (ν q) := isFiniteMeasure_of_le μ (hd q)
  have he (q : ℚ) := Measure.absolutelyContinuous_of_le (hd q)
  have hb : ∀ᵐ a ∂μ, ∀ q, g a q ∈ Icc (0:ℝ) 1 := by
    refine ae_all_iff.mpr fun q => (Measure.rnDeriv_le_one_of_le (hd q)).mono fun a ha => ?_
    exact ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.one_ne_top ha).trans_eq
      ENNReal.toReal_one⟩
  have hmono : ∀ᵐ a ∂μ, ∀ p q : ℚ, p ≤ q → g a p ≤ g a q := by
    refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ?_
    by_cases h : p ≤ q
    · have hle : (ν p).rnDeriv μ ≤ᵐ[μ] (ν q).rnDeriv μ := by
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite ((ν p).measurable_rnDeriv μ)
          fun A _ _ => ?_
        rw [Measure.setLIntegral_rnDeriv (he p),Measure.setLIntegral_rnDeriv (he q)]
        exact hm h A
      exact (hle.and (Measure.rnDeriv_lt_top (ν q) μ)).mono fun a ha _ =>
        ENNReal.toReal_mono ha.2.ne ha.1
    exact ae_of_all _ fun _ hpq => (h hpq).elim
  let S := {a | (∀ q, g a q ∈ Icc (0:ℝ) 1) ∧ Monotone (g a)}
  have hs : μ Sᶜ = 0 := (hb.and hmono).mono fun _ ha =>
    ⟨ha.1,fun p q => ha.2 p q⟩
  let G := (toMeasurable μ Sᶜ)ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable μ Sᶜ).compl
  have hsub : G ⊆ S := compl_subset_comm.mp (subset_toMeasurable μ Sᶜ)
  have hgood : ∀ᵐ a ∂μ, a ∈ G := by
    rw [ae_iff]
    change μ Gᶜ = 0
    rw [show Gᶜ = toMeasurable μ Sᶜ from compl_compl _, measure_toMeasurable, hs]
  refine ⟨G.indicator g, hg.indicator hG, ?_, ?_, fun A q => ?_⟩
  · intro a q
    by_cases ha : a ∈ G
    · rw [indicator_of_mem ha]
      exact (hsub ha).1 q
    rw [indicator_of_notMem ha]
    exact ⟨le_rfl,zero_le_one⟩
  · intro a
    by_cases ha : a ∈ G
    · rw [indicator_of_mem ha]
      exact (hsub ha).2
    rw [indicator_of_notMem ha]
    exact fun _ _ _ => le_rfl
  refine (integral_congr_ae ?_).trans (Measure.setIntegral_toReal_rnDeriv (he q) A)
  exact (ae_restrict_of_ae hgood).mono fun a ha =>
    congrFun (indicator_of_mem ha g) q

/-- A family of finite event laws, countably additive in the event for each target set,
admits one Markov kernel simultaneously realizing every measurable restriction. -/
theorem exists_kernel_of_eventLaws {β : Type*} [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] (N : Set α → Measure β) (hm : ∀ A, MeasurableSet A → N A univ = μ A)
    (hν : ∀ B, MeasurableSet B → ∃ ν : Measure α, ∀ A, MeasurableSet A → ν A = N A B) :
    ∃ K : Kernel α β, IsMarkovKernel K ∧ ∀ A, MeasurableSet A → K ∘ₘ (μ.restrict A) = N A := by
  let e := embeddingReal β
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal β
  let M := fun A => (N A).map e
  have hM : ∀ A, MeasurableSet A → M A univ = μ A := fun A hA =>
    (Measure.map_apply he.measurable MeasurableSet.univ).trans (hm A hA)
  have hq (q : ℚ) := hν (e ⁻¹' Iic (q:ℝ)) (he.measurable measurableSet_Iic)
  let ν := fun q => (hq q).choose
  have heq (q : ℚ) (A : Set α) (hA : MeasurableSet A) :
      ν q A = M A (Iic (q:ℝ)) :=
    ((hq q).choose_spec A hA).trans (Measure.map_apply he.measurable measurableSet_Iic).symm
  have hd : ∀ q, ν q ≤ μ := by
    intro q
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [heq q A hA, ← hM A hA]
    exact measure_mono (subset_univ _)
  have hmono : Monotone ν := by
    intro p q hpq
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [heq p A hA,heq q A hA]
    exact measure_mono (Iic_subset_Iic.mpr (Rat.cast_le.mpr hpq))
  obtain ⟨f,hf,hb,hfmono,hint⟩ := monotone_eventDensities ν hd hmono
  have hi (A : Set α) (hA : MeasurableSet A) (q : ℚ) :
      (∫ a in A, f a q ∂μ) = (M A).real (Iic (q:ℝ)) :=
    (hint A q).trans (congrArg ENNReal.toReal (heq q A hA))
  have hg := ae_ratStieltjesPoint_of_eventLaws hf hb hfmono fun A hA => ⟨M A,hM A hA,hi A hA⟩
  obtain ⟨K,hK,h⟩ := exists_kernel_of_eventRatCDF M hM f hf hg hi
  exact exists_kernel_of_eventMap N he K hK h

end DufetelleMath.MeasureTheory
