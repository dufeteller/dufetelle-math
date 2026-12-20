import Foundations.Analysis.FejerFiniteFourierPrice
import Foundations.Analysis.FejerPayoffExpectation

/-! Characteristic expectation formula for bounded payoffs with negligible jumps. -/

open AddCircle Filter MeasureTheory
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- The finite characteristic sums of the Fejér means converge to the
price for every bounded Borel payoff continuous almost everywhere for
the pricing measure. -/
theorem tendsto_fourierFejer_characteristic_payoff {T : ℝ} [Fact (0 < T)]
    (μ : Measure (AddCircle T)) [IsFiniteMeasure μ]
    {f : AddCircle T → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B)
    (hC : ∀ᵐ u ∂μ, ContinuousAt f u) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (N+1), ∑ l ∈ Finset.range (N+1),
      fourierCoeff f ((k : ℤ)-(l : ℤ))*(∫ u, fourier ((k : ℤ)-(l : ℤ)) u ∂μ))/((N+1 : ℕ) : ℂ))
      atTop (𝓝 (∫ u, f u ∂μ)) := by
  apply (tendsto_integral_addCircleFejerMean μ hf hB hC).congr
  intro N
  exact integral_addCircleFejerMean_eq_characteristic μ (N+1) hf hB

end DufetelleMath.Analysis
