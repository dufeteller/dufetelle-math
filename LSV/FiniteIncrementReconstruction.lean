/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.FiniteIncrementReconstruction

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false

namespace LSV

noncomputable section

/-- Finite reconstruction of the values of a real-valued process. -/
def finiteIncrementsToValues {ι : Type*} [LinearOrder ι]
    (I : Finset ι) : (Fin I.card → ℝ) →L[ℝ] (I → ℝ) :=
  finiteIncrementsToValuesLinear I

/-- The selected real-valued process values are recovered by cumulative
summation when the process starts at zero almost surely. -/
theorem finiteIncrementsToValues_ae {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] [OrderBot ι] (μ : Measure Ω) (W : ι → Ω → ℝ)
    (hzero : W ⊥=ᵐ[μ](fun _ => 0)) (I : Finset ι) :
    (fun ω => I.restrict (W · ω))=ᵐ[μ]
      (finiteIncrementsToValues I) ∘
        (fun ω i => W (finiteTimesWithBottom I i.succ) ω-
          W (finiteTimesWithBottom I i.castSucc) ω) :=
  finiteIncrementsToValuesLinear_ae μ W hzero I

end

end LSV
