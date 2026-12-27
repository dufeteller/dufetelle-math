/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.WeightedProducts
import LSV.SupermartingaleConstantExpectation
import Mathlib.Probability.Process.LocalProperty
import Foundations.Probability.NonnegativeLocalMartingale

/-!
# Historical import for nonnegative local martingales

The pointwise-nonnegativity formulations remain available on the
original path. The Foundations results use nonnegativity on a single
full-measure event.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV
noncomputable section

/-- Historical pointwise-nonnegativity formulation of the local
martingale supermartingale criterion. -/
theorem nonnegative_local_martingale_supermartingale
    {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ι (inferInstance:MeasurableSpace Ω))
    (X : ι→Ω→ℝ) (hXa : StronglyAdapted ℱ X)
    (hXi : ∀t,Integrable (X t) μ) (hX0 : ∀t ω,0≤X t ω)
    (hX : Locally (fun Z=>Martingale Z ℱ μ) ℱ X μ) :
    Supermartingale X ℱ μ :=
  ae_nonnegative_local_martingale_supermartingale μ ℱ X hXa hXi
    (ae_of_all μ fun ω t => hX0 t ω) hX

/-- Historical pointwise-nonnegativity formulation of the constant
expectation criterion. -/
theorem nonnegative_local_martingale_of_constant_expectation
    {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ι (inferInstance:MeasurableSpace Ω))
    (X : ι→Ω→ℝ) (hXa : StronglyAdapted ℱ X)
    (hXi : ∀t,Integrable (X t) μ) (hX0 : ∀t ω,0≤X t ω)
    (hX : Locally (fun Z=>Martingale Z ℱ μ) ℱ X μ)
    (hc : ∀s t,s≤t→(∫ω,X t ω ∂μ)=(∫ω,X s ω ∂μ)) :
    Martingale X ℱ μ :=
  ae_nonnegative_local_martingale_of_constant_expectation μ ℱ X hXa hXi
    (ae_of_all μ fun ω t => hX0 t ω) hX hc

end
end LSV
