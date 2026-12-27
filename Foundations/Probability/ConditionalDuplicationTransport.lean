/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.ConditionalJointPast

/-! A change of input coordinates for a single conditional duplication law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace LSV

variable {E E' Z Ω : Type*} [MeasurableSpace E] [MeasurableSpace E']
  [MeasurableSpace Z] [MeasurableSpace Ω]

/-- Changing only the input coordinate of a measure-kernel product pulls the
kernel back by the inverse equivalence. -/
theorem compProd_map_input_equiv (μ : Measure E) [IsProbabilityMeasure μ]
    (K : Kernel E Z) [IsMarkovKernel K] (e : E ≃ᵐ E') :
    (μ ⊗ₘ K).map (Prod.map e id) =
      μ.map e ⊗ₘ K.comap e.symm e.symm.measurable := by
  have hm : Measurable (Prod.map e (id : Z → Z)) := e.measurable.prodMap measurable_id
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable]
  refine lintegral_congr_ae (ae_of_all _ fun i => ?_)
  dsimp only
  rw [Kernel.comap_apply, MeasurableEquiv.symm_apply_apply]
  rfl

/-- Under an invertible measurable change of input coordinates, the global
conditional duplicate is exactly the duplicate in the new coordinates. -/
theorem duplicateLaw_map_input_equiv [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Ω → E) (X : Ω → Z)
    (hI : Measurable I) (hX : Measurable X) (e : E ≃ᵐ E') :
    (duplicateLaw (μ.map I) (condDistrib X I μ)).map
      (Prod.map e (id : Z × Z → Z × Z)) =
      duplicateLaw (μ.map (e ∘ I)) (condDistrib X (e ∘ I) μ) := by
  let K := condDistrib X I μ
  let : IsProbabilityMeasure (μ.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  have heI : Measurable (e ∘ I) := e.measurable.comp hI
  have hm : (μ.map I).map e = μ.map (e ∘ I) := Measure.map_map e.measurable hI
  have hk : condDistrib X (e ∘ I) μ =ᵐ[μ.map (e ∘ I)]
      K.comap e.symm e.symm.measurable := by
    apply condDistrib_ae_eq_of_measure_eq_compProd heI.aemeasurable hX.aemeasurable
    rw [← hm, ← compProd_map_input_equiv _ K e]
    dsimp only [K]
    rw [compProd_map_condDistrib hI.aemeasurable hX.aemeasurable,
      Measure.map_map (e.measurable.prodMap measurable_id) (hI.prodMk hX)]
    rfl
  unfold duplicateLaw
  change ((μ.map I) ⊗ₘ (K ×ₖ K)).map _ = _
  rw [compProd_map_input_equiv _ (K ×ₖ K) e, hm]
  apply Measure.compProd_congr
  filter_upwards [hk] with i hi
  rw [Kernel.prod_apply, hi]
  change (K ×ₖ K) (e.symm i) = (K (e.symm i)).prod (K (e.symm i))
  exact Kernel.prod_apply _ _ _

/-- Fixed-time compatibility holds on the original duplication law whenever
its input has measurable past/future coordinates and the source future is
independent of the source past. The law in the conclusion does not depend on
which coordinate split is used. -/
theorem source_duplicate_indep_of_input_equiv {P F Y : Type*}
    [MeasurableSpace P] [MeasurableSpace F] [MeasurableSpace Y]
    [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Ω → E) (X : Ω → Z)
    (hI : Measurable I) (hX : Measurable X) (e : E ≃ᵐ P × F)
    (stop : Z → Y) (hs : Measurable stop)
    (hind : (fun ω => ((e (I ω)).1, stop (X ω))) ⟂ᵢ[μ] (fun ω => (e (I ω)).2)) :
    (fun w : E × (Z × Z) => ((e w.1).1, (stop w.2.1, stop w.2.2)))
      ⟂ᵢ[duplicateLaw (μ.map I) (condDistrib X I μ)] (fun w => (e w.1).2) := by
  let ν := duplicateLaw (μ.map I) (condDistrib X I μ)
  let : IsProbabilityMeasure (μ.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ν := by unfold ν duplicateLaw; infer_instance
  let changeInput : E × (Z × Z) → (P × F) × (Z × Z) := Prod.map e id
  have hchange : Measurable changeInput := e.measurable.prodMap measurable_id
  let past : (P × F) × (Z × Z) → P × (Y × Y) :=
    fun w => (w.1.1, (stop w.2.1, stop w.2.2))
  let future : (P × F) × (Z × Z) → F := fun w => w.1.2
  have hp : Measurable past := by fun_prop
  have hf : Measurable future := by fun_prop
  have heI : Measurable (e ∘ I) := e.measurable.comp hI
  have hsplit : past ⟂ᵢ[ν.map changeInput] future := by
    change past ⟂ᵢ[(duplicateLaw (μ.map I) (condDistrib X I μ)).map
      (Prod.map e (id : Z × Z → Z × Z))] future
    rw [duplicateLaw_map_input_equiv μ I X hI hX e]
    exact source_duplicate_indep μ (fun ω => (e (I ω)).1) (fun ω => (e (I ω)).2) X stop
      (measurable_fst.comp heI) (measurable_snd.comp heI) hX hs hind
  change (past ∘ changeInput) ⟂ᵢ[ν] (future ∘ changeInput)
  apply (indepFun_iff_map_prod_eq_prod_map_map (hp.comp hchange).aemeasurable
    (hf.comp hchange).aemeasurable).2
  have h := hsplit.map_prod_eq_prod_map_map hp.aemeasurable hf.aemeasurable
  rwa [Measure.map_map (hp.prodMk hf) hchange, Measure.map_map hp hchange,
    Measure.map_map hf hchange] at h

end LSV
