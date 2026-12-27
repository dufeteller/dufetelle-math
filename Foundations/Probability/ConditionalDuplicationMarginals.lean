/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.ConditionalDuplication

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
variable {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]

/-- The left projection of the conditionally independent coupling preserves
    the joint input/solution law, not merely the marginal of the solution. -/
theorem duplicate_left_map (μ : Measure E) [IsProbabilityMeasure μ]
    (K : Kernel E Z) [IsMarkovKernel K] :
    (duplicateLaw μ K).map (fun w => (w.1,w.2.1)) = μ ⊗ₘ K := by
  have hm : Measurable (fun w : E × (Z × Z) => (w.1,w.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, duplicateLaw, Measure.compProd_apply (hm hs),
    Measure.compProd_apply hs]
  refine lintegral_congr_ae (ae_of_all _ fun i => ?_)
  dsimp only
  rw [Kernel.prod_apply]
  have hset : Prod.mk i ⁻¹' ((fun w : E × (Z × Z) => (w.1,w.2.1)) ⁻¹' s) =
      (Prod.mk i ⁻¹' s) ×ˢ (univ : Set Z) := by ext w; simp
  rw [hset, Measure.prod_prod, measure_univ, mul_one]

/-- Same property for the right projection. -/
theorem duplicate_right_map (μ : Measure E) [IsProbabilityMeasure μ]
    (K : Kernel E Z) [IsMarkovKernel K] :
    (duplicateLaw μ K).map (fun w => (w.1,w.2.2)) = μ ⊗ₘ K := by
  have hm : Measurable (fun w : E × (Z × Z) => (w.1,w.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, duplicateLaw, Measure.compProd_apply (hm hs),
    Measure.compProd_apply hs]
  refine lintegral_congr_ae (ae_of_all _ fun i => ?_)
  dsimp only
  rw [Kernel.prod_apply]
  have hset : Prod.mk i ⁻¹' ((fun w : E × (Z × Z) => (w.1,w.2.2)) ⁻¹' s) =
      (univ : Set Z) ×ˢ (Prod.mk i ⁻¹' s) := by ext w; simp
  rw [hset, Measure.prod_prod, measure_univ, one_mul]

/-- Discharge the coding hypothesis for uncountable standard Borel spaces
    using the existing Mathlib Borel isomorphism theorem. -/
theorem disintegrated_decoder_uncountable {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Z] [Nonempty Z] (hZ : ¬ Countable Z)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Ω → E) (X : Ω → Z)
    (hI : Measurable I) (hX : Measurable X)
    (hd : ∀ᵐ w ∂(duplicateLaw (μ.map I) (condDistrib X I μ)), w.2.1 = w.2.2) :
    ∃ F : E → Z, Measurable F ∧ X =ᵐ[μ] (F ∘ I) :=
  disintegrated_decoder μ I X hI hX (PolishSpace.measurableEquivNatBoolOfNotCountable hZ) hd

/-- Cylinder weights for the enlarged past. This is the exact identity
    used by the compatibility proof; it does not assert independence. -/
theorem duplicate_rectangle (μ : Measure E) [IsProbabilityMeasure μ]
    (K : Kernel E Z) [IsMarkovKernel K]
    (A : Set E) (B C : Set Z) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    duplicateLaw μ K (A ×ˢ (B ×ˢ C)) =
      ∫⁻ i in A, K i B * K i C ∂μ := by
  rw [duplicateLaw, Measure.compProd_apply_prod hA (hB.prod hC)]
  simp only [Kernel.prod_apply_prod]

/-- Each projection of the canonical duplication recovers the original path
law and the same input almost surely. The input equality follows from the
support of the original joint law, not just from equality of marginals. -/
theorem canonical_duplicate_projections [MeasurableEq E]
    [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (I : Z → E) (hI : Measurable I) :
    let R := duplicateLaw (μ.map I) (condDistrib id I μ)
    (HasLaw (fun w : E × (Z × Z) => w.2.1) μ R) ∧
    (HasLaw (fun w : E × (Z × Z) => w.2.2) μ R) ∧
    ∀ᵐ w ∂R, I w.2.1 = w.1 ∧ I w.2.2 = w.1 := by
  let R := duplicateLaw (μ.map I) (condDistrib id I μ)
  let : IsProbabilityMeasure (μ.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let J : Z → E × Z := fun z => (I z, z)
  have hJ : Measurable J := hI.prodMk measurable_id
  have hJlaw : μ.map J = μ.map I ⊗ₘ condDistrib id I μ :=
    (compProd_map_condDistrib hI.aemeasurable measurable_id.aemeasurable).symm
  let L : E × (Z × Z) → E × Z := fun w => (w.1, w.2.1)
  let U : E × (Z × Z) → E × Z := fun w => (w.1, w.2.2)
  have hL : Measurable L := by fun_prop
  have hU : Measurable U := by fun_prop
  have hl : R.map L = μ.map J := (duplicate_left_map _ _).trans hJlaw.symm
  have hu : R.map U = μ.map J := (duplicate_right_map _ _).trans hJlaw.symm
  have hlaw (P : E × (Z × Z) → E × Z) (hp : Measurable P) (he : R.map P = μ.map J) :
      HasLaw (Prod.snd ∘ P) μ R := by
    refine ⟨(measurable_snd.comp hp).aemeasurable, ?_⟩
    rw [← Measure.map_map measurable_snd hp, he, Measure.map_map measurable_snd hJ]
    exact Measure.map_id
  have hgraph : ∀ᵐ w ∂μ.map J, I w.2 = w.1 := (ae_map_iff hJ.aemeasurable
    (measurableSet_eq_fun (hI.comp measurable_snd) measurable_fst)).2 (ae_of_all _ fun _ => rfl)
  have hin (P : E × (Z × Z) → E × Z) (hp : Measurable P) (he : R.map P = μ.map J) :
      ∀ᵐ w ∂R, I (P w).2 = (P w).1 := by
    rw [← he] at hgraph
    exact ae_of_ae_map hp.aemeasurable hgraph
  exact ⟨hlaw L hL hl, hlaw U hU hu, (hin L hL hl).and (hin U hU hu)⟩

end
end LSV
