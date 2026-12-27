/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.ConditionalDuplication

/-! Past factors for measurable decoders when the source future is independent. -/

open MeasureTheory ProbabilityTheory Set Filter

set_option autoImplicit false

namespace LSV

/-- A past observable which is a measurable function of the full input can
ignore future input when the future is independent of the past pair. Fubini
selects a single future value for which the representation holds almost surely. -/
theorem measurable_past_factor_of_indep_future {Ω P F Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace F] [MeasurableSpace Y]
    [MeasurableEq Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → P) (D : Ω → F) (B : Ω → Y) (hA : Measurable A) (hD : Measurable D)
    (hB : Measurable B) (hind : (fun ω => (A ω, B ω)) ⟂ᵢ[μ] D)
    (g : P × F → Y) (hg : Measurable g) (he : ∀ᵐ ω ∂μ, B ω = g (A ω, D ω)) :
    ∃ f : P → Y, Measurable f ∧ B =ᵐ[μ] (f ∘ A) := by
  let ν := μ.map (fun ω => (A ω, B ω))
  let ρ := μ.map D
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have hm := (hA.prodMk hB).prodMk hD
  have hs : MeasurableSet {w : (P × Y) × F | w.1.2 = g (w.1.1, w.2)} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have he' : ∀ᵐ w ∂μ.map (fun ω => ((A ω, B ω), D ω)),
      w.1.2 = g (w.1.1, w.2) := (ae_map_iff hm.aemeasurable hs).2 he
  rw [hind.map_prod_eq_prod_map_map (hA.prodMk hB).aemeasurable hD.aemeasurable] at he'
  have hD' : ∀ᵐ d ∂ρ, ∀ᵐ w ∂ν, w.2 = g (w.1, d) :=
    (Measure.ae_ae_comm hs).1 (Measure.ae_ae_of_ae_prod he')
  obtain ⟨d, hd⟩ := hD'.exists
  refine ⟨fun a => g (a, d), hg.comp (measurable_id.prodMk measurable_const), ?_⟩
  exact ae_of_ae_map (hA.prodMk hB).aemeasurable hd

/-- When conditional duplication is diagonal, one measurable decoder realizes
 the full solution. Each stopped observable of that same decoder has a past-only
 factor for every supplied past/future split compatible with the source. -/
theorem disintegrated_nonanticipative_decoder {Ω E Z ι Y : Type*}
    {P F : ι → Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Z]
    [∀ i, MeasurableSpace (P i)] [∀ i, MeasurableSpace (F i)]
    [MeasurableSpace Y] [MeasurableEq Y] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Ω → E) (X : Ω → Z)
    (hI : Measurable I) (hX : Measurable X) (code : Z ≃ᵐ (ℕ → Bool))
    (hd : ∀ᵐ w ∂(duplicateLaw (μ.map I) (condDistrib X I μ)), w.2.1 = w.2.2)
    (split : ∀ i, E ≃ᵐ P i × F i) (stop : ι → Z → Y) (hs : ∀ i, Measurable (stop i))
    (hind : ∀ i, (fun ω => ((split i (I ω)).1, stop i (X ω)))
      ⟂ᵢ[μ] (fun ω => (split i (I ω)).2)) :
    ∃ G : E → Z, Measurable G ∧ X =ᵐ[μ] (G ∘ I) ∧
      ∀ i, ∃ f : P i → Y, Measurable f ∧
        ∀ᵐ ω ∂μ, stop i (G (I ω)) = f (split i (I ω)).1 := by
  obtain ⟨G, hG, he⟩ := disintegrated_decoder μ I X hI hX code hd
  refine ⟨G, hG, he, fun i => ?_⟩
  let g : P i × F i → Y := stop i ∘ G ∘ (split i).symm
  have hg : Measurable g := (hs i).comp (hG.comp (split i).symm.measurable)
  have he' : ∀ᵐ ω ∂μ, stop i (X ω) = g ((split i (I ω)).1, (split i (I ω)).2) := by
    filter_upwards [he] with ω hω
    simpa [g, Function.comp_def] using congrArg (stop i) hω
  have hm := (split i).measurable.comp hI
  obtain ⟨f, hf, hfac⟩ := measurable_past_factor_of_indep_future μ
    (fun ω => (split i (I ω)).1) (fun ω => (split i (I ω)).2) (fun ω => stop i (X ω))
    (measurable_fst.comp hm) (measurable_snd.comp hm) ((hs i).comp hX) (hind i) g hg he'
  refine ⟨f, hf, ?_⟩
  filter_upwards [he, hfac] with ω hω hw
  exact (congrArg (stop i) hω).symm.trans hw

end LSV
