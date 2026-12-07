import LSV.FiniteHorizonBrownian
import DufetelleMath.Probability.BrownianFiltrationCompletion

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Brownian motion remains Brownian in this explicitly constructed
augmentation. No right-continuity or completeness assumption is added. -/
theorem FiniteHorizonBrownian.relativeCompleted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {T : ℝ} {hT : 0≤T} {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) T → Ω → ℝ} (hW : FiniteHorizonBrownian T hT μ ℱ W) :
    FiniteHorizonBrownian T hT μ (relativeCompletedFiltration μ ℱ) W :=
  hW.relativeCompleted_core

end
end LSV
