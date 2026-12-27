/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.ConditionalPastKernel
import Foundations.Probability.ConditionalDuplication

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
variable {P F Y Z : Type*} [mP : MeasurableSpace P] [mF : MeasurableSpace F]
  [MeasurableSpace Y] [MeasurableSpace Z]

/-- Mapping both copies to their stopped paths commutes with the conditional
product. This is a joint law, not just equality of two marginals. -/
theorem duplicate_stop_map (m : Measure (P × F)) [IsProbabilityMeasure m]
    (K : Kernel (P × F) Z) [IsMarkovKernel K]
    (stop : Z → Y) (hs : Measurable stop) :
    (duplicateLaw m K).map (Prod.map id (Prod.map stop stop)) =
      duplicateLaw m (K.map stop) := by
  rw [duplicateLaw, duplicateLaw, ← Measure.compProd_map (hs.prodMap hs),
    ← Kernel.map_prod_map K K hs hs]

/-- Core Y2 law: past of both copies and future input factor as a product.
The premise is a *kernel* equality on stopped paths, established by PastKernel. -/
theorem duplicate_joint_past_law (p : Measure P) (f : Measure F)
    [IsProbabilityMeasure p] [IsProbabilityMeasure f]
    (K : Kernel (P × F) Z) [IsMarkovKernel K]
    (L : Kernel P Y) [IsMarkovKernel L]
    (stop : Z → Y) (hs : Measurable stop)
    (hK : K.map stop =ᵐ[p.prod f] L.comap (Prod.fst : P × F → P) (@measurable_fst P F mP mF)) :
    (duplicateLaw (p.prod f) K).map
      (fun w => ((w.1.1,(stop w.2.1,stop w.2.2)),w.1.2)) =
        (p ⊗ₘ (L ×ₖ L)).prod f := by
  let r : ((P × F) × (Y × Y)) → (P × (Y × Y)) × F :=
    fun w => ((w.1.1,w.2),w.1.2)
  have hr : Measurable r := by fun_prop
  have hpair : (K.map stop ×ₖ K.map stop) =ᵐ[p.prod f]
      (L ×ₖ L).comap (Prod.fst : P × F → P) (@measurable_fst P F mP mF) := by
    filter_upwards [hK] with i hi
    rw [Kernel.prod_apply, hi, Kernel.comap_apply]
    change (L i.1).prod (L i.1) = (L ×ₖ L) i.1
    rw [Kernel.prod_apply]
  have he : duplicateLaw (p.prod f) (K.map stop) =
      (p.prod f) ⊗ₘ (L ×ₖ L).comap (Prod.fst : P × F → P) (@measurable_fst P F mP mF) :=
    Measure.compProd_congr hpair
  have hrev : (((p ⊗ₘ (L ×ₖ L)).prod f).map
      (fun w : (P × (Y × Y)) × F => ((w.1.1,w.2),w.1.2))).map r =
      (p ⊗ₘ (L ×ₖ L)).prod f := by
    rw [Measure.map_map hr (by fun_prop)]
    change ((p ⊗ₘ (L ×ₖ L)).prod f).map id = _
    rw [Measure.map_id]
  calc
    _ = ((duplicateLaw (p.prod f) K).map (Prod.map id (Prod.map stop stop))).map r := by
      rw [Measure.map_map hr (measurable_id.prodMap (hs.prodMap hs))] <;> rfl
    _ = (duplicateLaw (p.prod f) (K.map stop)).map r := by
      rw [duplicate_stop_map _ K stop hs]
    _ = (p ⊗ₘ (L ×ₖ L)).prod f := by
      rw [he, ← reorder_past_future p f (L ×ₖ L)]
      exact hrev

/-- Extract genuine independence from the factorized law. This avoids a
second pi-lambda argument and treats all past events simultaneously. -/
theorem independent_of_product_law {Ω A D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace D]
    (m : Measure Ω) [IsProbabilityMeasure m]
    (past : Ω → A) (future : Ω → D) (hp : Measurable past) (hf : Measurable future)
    (a : Measure A) (d : Measure D) [IsProbabilityMeasure a] [IsProbabilityMeasure d]
    (hl : m.map (fun w => (past w,future w)) = a.prod d) :
    past ⟂ᵢ[m] future := by
  have ha : m.map past = a := by
    rw [← Measure.fst_map_prodMk hp hf, hl, Measure.fst_prod]
  have hd : m.map future = d := by
    rw [← Measure.snd_map_prodMk hp hf, hl, Measure.snd_prod]
  exact (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hf.aemeasurable).2
    (by rw [hl, ha, hd])

/-- Independence of the whole enlarged past and future vector, under the
fixed-time split of the input. No Brownian increments are assumed independent
under the duplicated law itself. -/
theorem duplicate_joint_past_indep (p : Measure P) (f : Measure F)
    [IsProbabilityMeasure p] [IsProbabilityMeasure f]
    (K : Kernel (P × F) Z) [IsMarkovKernel K]
    (L : Kernel P Y) [IsMarkovKernel L]
    (stop : Z → Y) (hs : Measurable stop)
    (hK : K.map stop =ᵐ[p.prod f] L.comap (Prod.fst : P × F → P) (@measurable_fst P F mP mF)) :
    (fun w : (P × F) × (Z × Z) => (w.1.1,(stop w.2.1,stop w.2.2)))
      ⟂ᵢ[duplicateLaw (p.prod f) K] (fun w => w.1.2) := by
  let : IsProbabilityMeasure (duplicateLaw (p.prod f) K) := by
    unfold duplicateLaw
    infer_instance
  exact independent_of_product_law _ _ _ (by fun_prop) (by fun_prop) _ _
    (duplicate_joint_past_law p f K L stop hs hK)

/-- End-to-end fixed-time Y2 for a source with independent future: all
conditional kernel and product law hypotheses are derived, not assumed. -/
theorem source_duplicate_indep {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → P) (D : Ω → F) (X : Ω → Z) (stop : Z → Y)
    (hA : Measurable A) (hD : Measurable D) (hX : Measurable X) (hs : Measurable stop)
    (hind : (fun ω => (A ω,stop (X ω))) ⟂ᵢ[μ] D) :
    (fun w : (P × F) × (Z × Z) => (w.1.1,(stop w.2.1,stop w.2.2)))
      ⟂ᵢ[duplicateLaw (μ.map (fun ω => (A ω,D ω)))
        (condDistrib X (fun ω => (A ω,D ω)) μ)] (fun w => w.1.2) := by
  have hi : A ⟂ᵢ[μ] D := by
    simpa only [Function.comp_def, id_eq] using hind.comp measurable_fst measurable_id
  have hinput := hi.map_prod_eq_prod_map_map hA.aemeasurable hD.aemeasurable
  have hk := mapped_past_kernel_ignores_future μ A D X stop hA hD hX hs hind hinput
  let : IsProbabilityMeasure (μ.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  rw [hinput] at hk ⊢
  exact duplicate_joint_past_indep _ _ _ _ stop hs hk

end
end LSV
