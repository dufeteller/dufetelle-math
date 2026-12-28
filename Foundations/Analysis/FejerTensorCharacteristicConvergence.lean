/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.FejerTensorFiniteFourierPrice
import Foundations.Analysis.FejerTensorPayoffExpectation

/-! Taking two-fixing payoff expectations from joint characteristic values. -/

open AddCircle Filter MeasureTheory
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- The finite tensor characteristic sums converge to the price when the
joint law gives zero mass to discontinuities of the two-fixing payoff. -/
theorem tendsto_fourierTensorFejer_characteristic_payoff {T S : ℝ} [Fact (0 < T)] [Fact (0 < S)]
    (μ : Measure (AddCircle T × AddCircle S)) [IsFiniteMeasure μ]
    {f : AddCircle T × AddCircle S → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B)
    (hC : ∀ᵐ u ∂μ, ContinuousAt f u) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (N+1), ∑ l ∈ Finset.range (N+1),
      ∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N+1),
        addCircleTensorFourierCoeff f ((k : ℤ)-(l : ℤ),(i : ℤ)-(j : ℤ))*
        (∫ u, addCircleTensorFourier ((k : ℤ)-(l : ℤ),(i : ℤ)-(j : ℤ)) u ∂μ))/((N+1 : ℕ) : ℂ)^2)
      atTop (𝓝 (∫ u, f u ∂μ)) := by
  apply (tendsto_integral_addCircleTensorFejerMean μ hf hB hC).congr
  intro N
  exact integral_addCircleTensorFejerMean_eq_characteristic μ (N+1) hf hB

end DufetelleMath.Analysis
