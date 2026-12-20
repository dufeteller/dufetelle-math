import Foundations.Analysis.ContinuousBandMixedProducts

/-! Physical representatives of mixed time-price band products. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α X : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Time : Type*} [MeasurableSpace Time] {τ : Measure Time}

/-- The supremum-time vector orientation produces the physical product at almost all times and prices. -/
theorem mixedContinuousBandVectorMul_ae (u : Lp C(α,X) ⊤ τ) (b : Lp (Lp ℝ 2 μ) 2 τ) :
    ∀ᵐ t ∂τ, bochnerBilinearMixed continuousBandVectorMul u b t =ᵐ[μ] fun x => b t x • u t x := by
  filter_upwards [bochnerBilinearMixed_ae continuousBandVectorMul u b] with t ht
  rw [ht]
  exact continuousBandVectorMul_ae (u t) (b t)

/-- The square-time vector orientation has the same physical representative. -/
theorem mixedContinuousBandVectorMul_flip_ae (b : Lp (Lp ℝ 2 μ) ⊤ τ) (u : Lp C(α,X) 2 τ) :
    ∀ᵐ t ∂τ, bochnerBilinearMixed (continuousBandVectorMul (μ := μ) (X := X)).flip b u t =ᵐ[μ]
      fun x => b t x • u t x := by
  filter_upwards [bochnerBilinearMixed_ae (continuousBandVectorMul (μ := μ) (X := X)).flip b u] with t ht
  rw [ht]
  exact continuousBandVectorMul_ae (u t) (b t)

end DufetelleMath.Analysis
