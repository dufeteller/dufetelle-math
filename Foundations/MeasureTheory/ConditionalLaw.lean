/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Conditional expectation under transport of a law

A conditional mean identified under a pushforward law can be pulled back
along the measurable map defining that law. The conditioning observable
is transported along the same map. The result applies to integrable
Banach-valued variables on finite measure spaces.
-/

open MeasureTheory Set Filter

namespace LSV

/-- Pull a conditional mean back from the law of `Z`, conditioning on the
pullback of the same observable. Integrability of the specified conditional
mean follows from its almost-everywhere identification. -/
theorem _root_.DufetelleMath.MeasureTheory.conditional_expectation_of_observable_law
    {Ω E X F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure Ω) [IsFiniteMeasure μ] (κ : Measure E) [IsFiniteMeasure κ]
    (Z : Ω → E) (hZ : Measurable Z) (hLaw : μ.map Z = κ)
    (g : E → X) (hg : Measurable g) (V : E → F) (M : X → F)
    (hM : StronglyMeasurable M) (hV : Integrable V κ)
    (he : (M ∘ g) =ᵐ[κ] κ[V | MeasurableSpace.comap g inferInstance]) :
    (M ∘ g ∘ Z) =ᵐ[μ] μ[V ∘ Z | MeasurableSpace.comap (g ∘ Z) inferInstance] := by
  have hMi : Integrable (M ∘ g) κ := integrable_condExp.congr he.symm
  have hVmap : Integrable V (μ.map Z) := hLaw.symm ▸ hV
  have hMmap : Integrable (M ∘ g) (μ.map Z) := hLaw.symm ▸ hMi
  have hVpull := (integrable_map_measure hVmap.aestronglyMeasurable hZ.aemeasurable).mp hVmap
  have hMpull := (integrable_map_measure hMmap.aestronglyMeasurable hZ.aemeasurable).mp hMmap
  apply ae_eq_condExp_of_forall_setIntegral_eq (hg.comp hZ).comap_le hVpull
    (fun _ _ _ => hMpull.integrableOn) _ _
  · intro A hA _
    obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    have hpre : MeasurableSet (g ⁻¹' S) := hS.preimage hg
    have hcond : MeasurableSet[MeasurableSpace.comap g inferInstance] (g ⁻¹' S) := ⟨S, hS, rfl⟩
    calc
      (∫ ω in (g ∘ Z) ⁻¹' S, M (g (Z ω)) ∂μ) =
          ∫ z in g ⁻¹' S, M (g z) ∂μ.map Z :=
        (setIntegral_map hpre hMmap.aestronglyMeasurable hZ.aemeasurable).symm
      _ = ∫ z in g ⁻¹' S, V z ∂κ := by
        rw [hLaw]
        change (∫ z in g ⁻¹' S, (M ∘ g) z ∂κ) = ∫ z in g ⁻¹' S, V z ∂κ
        rw [setIntegral_congr_ae hpre (he.mono (fun _ h _ => h)),
          setIntegral_condExp hg.comap_le hV hcond]
      _ = ∫ ω in (g ∘ Z) ⁻¹' S, V (Z ω) ∂μ := by
        rw [← hLaw]
        exact setIntegral_map hpre hVmap.aestronglyMeasurable hZ.aemeasurable
  · exact (hM.comp_measurable (comap_measurable (g ∘ Z))).aestronglyMeasurable

end LSV
