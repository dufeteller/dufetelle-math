/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.Probability.FiniteHorizonBrownian
import Foundations.Probability.RelativeCompletion

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Brownian motion remains Brownian in this explicitly constructed
augmentation. No right-continuity or completeness assumption is added. -/
theorem FiniteHorizonBrownian.relativeCompleted_core {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {T : ℝ} {hT : 0≤T} {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) T → Ω → ℝ} (hW : FiniteHorizonBrownian T hT μ ℱ W) :
    FiniteHorizonBrownian T hT μ (relativeCompletedFiltration μ ℱ) W := by
  refine ⟨fun t => (hW.stronglyAdapted t).mono (le_relativeCompletedFiltration μ ℱ t),
    hW.continuous_ae,hW.zero_ae,hW.increment_law,?_⟩
  intro s t hst
  exact indep_relativeAeSigma_left μ _ _ (hW.increment_indep s t hst)

end
end LSV
