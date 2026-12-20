import Foundations.Analysis.FejerTensorCharacteristicConvergence

/-! Identification of a two-fixing payoff price by joint characteristic data. -/

open AddCircle Filter MeasureTheory
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- The two fixing characteristic expectations identify the expectation
of a bounded Borel payoff at common almost-everywhere continuity points. -/
theorem integral_eq_of_twoFixing_characteristic {T S : ℝ} [Fact (0 < T)] [Fact (0 < S)]
    (μ ν : Measure (AddCircle T × AddCircle S)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hChar : ∀ n : ℤ × ℤ, (∫ x, addCircleTensorFourier n x ∂μ) = ∫ x, addCircleTensorFourier n x ∂ν)
    {f : AddCircle T × AddCircle S → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B)
    (hμ : ∀ᵐ u ∂μ, ContinuousAt f u) (hν : ∀ᵐ u ∂ν, ContinuousAt f u) :
    (∫ u, f u ∂μ) = ∫ u, f u ∂ν := by
  have hEq (N : ℕ) : (∫ u, addCircleTensorFejerMean (N+1) f u ∂μ) =
      ∫ u, addCircleTensorFejerMean (N+1) f u ∂ν := by
    rw [integral_addCircleTensorFejerMean_eq_characteristic μ (N+1) hf hB,
      integral_addCircleTensorFejerMean_eq_characteristic ν (N+1) hf hB]
    simp_rw [hChar]
  exact tendsto_nhds_unique (tendsto_integral_addCircleTensorFejerMean μ hf hB hμ)
    ((tendsto_integral_addCircleTensorFejerMean ν hf hB hν).congr (fun N => (hEq N).symm))

end DufetelleMath.Analysis
