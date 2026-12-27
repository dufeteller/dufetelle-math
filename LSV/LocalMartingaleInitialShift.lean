/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedItoActualBracket
import Mathlib.Probability.Process.LocalProperty
import Foundations.Probability.LocalMartingaleInitialShift

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Adding an integrable initial random variable preserves local
martingales. The indicator at a zero localizing time is retained, so no
assumption that the new process starts at zero is needed. -/
theorem local_martingale_add_initial
    {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (X : ι → Ω → ℝ)
    (hX : ProbabilityTheory.Locally (fun Y => Martingale Y ℱ μ) ℱ X μ)
    (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ ⊥] H) (hi : Integrable H μ) :
    ProbabilityTheory.Locally (fun Y => Martingale Y ℱ μ) ℱ
      (fun t u => X t u + H u) μ := by
  exact local_martingale_add_initial_banach μ ℱ X hX H hH hi

end
end LSV
