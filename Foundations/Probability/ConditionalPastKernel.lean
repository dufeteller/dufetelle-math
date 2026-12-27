/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
variable {P F Y Ω : Type*} [mP : MeasurableSpace P] [mF : MeasurableSpace F]
  [MeasurableSpace Y] [MeasurableSpace Ω]

/-- Rearrange the product of a past/solution law and a future law.
This is the only rectangle-extension step in the past-kernel argument. -/
theorem reorder_past_future (p : Measure P) (f : Measure F)
    [IsProbabilityMeasure p] [IsProbabilityMeasure f]
    (L : Kernel P Y) [IsMarkovKernel L] :
    ((p ⊗ₘ L).prod f).map (fun w : (P × Y) × F => ((w.1.1,w.2),w.1.2)) =
      (p.prod f) ⊗ₘ L.comap (Prod.fst : P × F → P) (@measurable_fst P F mP mF) := by
  have hm : Measurable (fun w : (P × Y) × F => ((w.1.1,w.2),w.1.2)) := by fun_prop
  apply (Measure.ext_prod₃_iff').2
  intro A D B hA hD hB
  rw [Measure.map_apply hm ((hA.prod hD).prod hB)]
  have he : (fun w : (P × Y) × F => ((w.1.1,w.2),w.1.2)) ⁻¹' ((A ×ˢ D) ×ˢ B) =
      (A ×ˢ B) ×ˢ D := by
    ext w
    simp only [Set.mem_preimage,Set.mem_prod]
    tauto
  rw [he, Measure.prod_prod, Measure.compProd_apply_prod hA hB,
    Measure.compProd_apply_prod (hA.prod hD) hB, ← Measure.prod_restrict]
  simp only [Kernel.comap_apply]
  have hL : AEMeasurable (fun a : P => L a B) (p.restrict A) :=
    (Kernel.measurable_coe L hB).aemeasurable
  have hh := lintegral_prod_mul (μ := p.restrict A) (ν := f.restrict D)
    hL (show AEMeasurable (fun _ : F => (1 : ℝ≥0∞)) (f.restrict D) from aemeasurable_const)
  simpa only [mul_one,one_mul,lintegral_const,Measure.restrict_apply_univ] using hh.symm

/-- A source future independent of the past pair has a conditional law of
past solution given (past input, future input) that ignores future input.
No independence conditional on the full input is assumed. -/
theorem past_condDistrib_ignores_future (μ : Measure Ω) [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [Nonempty Y]
    (A : Ω → P) (D : Ω → F) (B : Ω → Y)
    (hA : Measurable A) (hD : Measurable D) (hB : Measurable B)
    (hind : (fun ω => (A ω,B ω)) ⟂ᵢ[μ] D)
    (hinput : μ.map (fun ω => (A ω,D ω)) = (μ.map A).prod (μ.map D)) :
    condDistrib B (fun ω => (A ω,D ω)) μ =ᵐ[μ.map (fun ω => (A ω,D ω))]
      (condDistrib B A μ).comap (Prod.fst : P × F → P) (@measurable_fst P F mP mF) := by
  let : IsProbabilityMeasure (μ.map A) := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (μ.map D) := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  apply condDistrib_ae_eq_of_measure_eq_compProd (hA.prodMk hD).aemeasurable hB.aemeasurable
  have hl := hind.map_prod_eq_prod_map_map (hA.prodMk hB).aemeasurable hD.aemeasurable
  let r : (P × Y) × F → (P × F) × Y := fun w => ((w.1.1,w.2),w.1.2)
  have hr : Measurable r := by fun_prop
  calc
    μ.map (fun ω => ((A ω,D ω),B ω)) =
        (μ.map (fun ω => ((A ω,B ω),D ω))).map r := by
      rw [Measure.map_map hr ((hA.prodMk hB).prodMk hD)]
      rfl
    _ = ((μ.map (fun ω => (A ω,B ω))).prod (μ.map D)).map r := by rw [hl]
    _ = ((μ.map A ⊗ₘ condDistrib B A μ).prod (μ.map D)).map r := by
      rw [compProd_map_condDistrib hA.aemeasurable hB.aemeasurable]
    _ = μ.map (fun ω => (A ω,D ω)) ⊗ₘ
          (condDistrib B A μ).comap (Prod.fst : P × F → P) (@measurable_fst P F mP mF) := by
      rw [hinput]
      exact reorder_past_future _ _ _

/-- The factorization applies to stopped paths or any measurable past
observable of the full solution. -/
theorem mapped_past_kernel_ignores_future {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → P) (D : Ω → F) (X : Ω → Z) (stop : Z → Y)
    (hA : Measurable A) (hD : Measurable D) (hX : Measurable X) (hs : Measurable stop)
    (hind : (fun ω => (A ω,stop (X ω))) ⟂ᵢ[μ] D)
    (hinput : μ.map (fun ω => (A ω,D ω)) = (μ.map A).prod (μ.map D)) :
    (condDistrib X (fun ω => (A ω,D ω)) μ).map stop =ᵐ[μ.map (fun ω => (A ω,D ω))]
      (condDistrib (stop ∘ X) A μ).comap (Prod.fst : P × F → P) (@measurable_fst P F mP mF) := by
  exact (condDistrib_comp (hA.prodMk hD).aemeasurable hX.aemeasurable hs).symm.trans
    (past_condDistrib_ignores_future μ A D (stop ∘ X) hA hD (hs.comp hX) hind hinput)

end
end LSV
