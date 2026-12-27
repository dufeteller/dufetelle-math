/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.RelativeCompletion
import Mathlib.Probability.HasLaw

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

namespace LSV

/-- An adapted map preserving the ambient law is still adapted after both
sigma-algebras are relatively completed. -/
theorem measurable_relativeAeSigma_pullback {Ω Ω' : Type*}
    (𝒢 : MeasurableSpace Ω') (ℱ : MeasurableSpace Ω)
    [m : MeasurableSpace Ω] [m' : MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') (X : Ω' → Ω)
    (hX : Measurable X) (hLaw : HasLaw X μ ν) (hpast : Measurable[𝒢, ℱ] X) :
    Measurable[relativeAeSigma ν 𝒢, relativeAeSigma μ ℱ] X := by
  rintro s ⟨hs, u, hu, he⟩
  refine ⟨hX hs, X ⁻¹' u, hpast hu, ?_⟩
  rw [← hLaw.map_eq] at he
  exact ae_of_ae_map hX.aemeasurable he

end LSV
