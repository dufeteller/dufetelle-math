/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerBilinearMixed
import Foundations.Analysis.BochnerScalarMultiplication
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Products of scalar and vector fields with complementary price-band norms. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {α X : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
  {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem norm_continuousMap_toLp_top_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(α,E)) : ‖ContinuousMap.toLp ⊤ μ ℝ f‖ ≤ ‖f‖ := by
  let R := ContinuousMap.toLp ⊤ μ ℝ (E := E)
  have hR : ‖R‖ ≤ 1 := by
    simpa only [ENNReal.toReal_top,inv_zero,Real.rpow_zero] using
      (ContinuousMap.toLp_norm_le (p := ⊤) (E := E) (𝕜 := ℝ) μ)
  exact (R.le_opNorm f).trans ((mul_le_mul_of_nonneg_right hR (norm_nonneg _)).trans_eq (one_mul _))

/-- The spatial scalar multiplier can be taken from the continuous
supremum-norm price-band space. -/
noncomputable def continuousBandScalarMul : C(α,ℝ) →L[ℝ] Lp X 2 μ →L[ℝ] Lp X 2 μ :=
  (bochnerScalarMul (p := 2)).comp (ContinuousMap.toLp ⊤ μ ℝ)

/-- The spatial vector can instead use the continuous supremum-norm band
space when the scalar uses the square norm. -/
noncomputable def continuousBandVectorMul : C(α,X) →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp X 2 μ :=
  (bochnerVectorMul (p := 2)).comp (ContinuousMap.toLp ⊤ μ ℝ)

theorem norm_continuousBandScalarMul_le (b : C(α,ℝ)) (u : Lp X 2 μ) :
    ‖continuousBandScalarMul b u‖ ≤ ‖b‖*‖u‖ :=
  (norm_bochnerScalarMul_le (ContinuousMap.toLp ⊤ μ ℝ b) u).trans
    (mul_le_mul_of_nonneg_right (norm_continuousMap_toLp_top_le (μ := μ) b) (norm_nonneg _))

theorem norm_continuousBandVectorMul_le (u : C(α,X)) (b : Lp ℝ 2 μ) :
    ‖continuousBandVectorMul u b‖ ≤ ‖u‖*‖b‖ :=
  (norm_bochnerVectorMul_le (ContinuousMap.toLp ⊤ μ ℝ u) b).trans
    (mul_le_mul_of_nonneg_right (norm_continuousMap_toLp_top_le (μ := μ) u) (norm_nonneg _))

omit [SecondCountableTopology α] in
theorem continuousBandScalarMul_ae (b : C(α,ℝ)) (u : Lp X 2 μ) :
    continuousBandScalarMul b u =ᵐ[μ] fun x => b x • u x := by
  let B := ContinuousMap.toLp ⊤ μ ℝ b
  filter_upwards [bochnerScalarMul_ae B u,ContinuousMap.coeFn_toLp (p := ⊤) μ (𝕜 := ℝ) b] with x h₀ h₁
  change bochnerScalarMul B u x = _
  rw [h₀,h₁]

theorem continuousBandVectorMul_ae (u : C(α,X)) (b : Lp ℝ 2 μ) :
    continuousBandVectorMul u b =ᵐ[μ] fun x => b x • u x := by
  let U := ContinuousMap.toLp ⊤ μ ℝ u
  filter_upwards [bochnerVectorMul_ae U b,ContinuousMap.coeFn_toLp (p := ⊤) μ (𝕜 := ℝ) u] with x h₀ h₁
  change bochnerVectorMul U b x = _
  rw [h₀,h₁]

variable {Time : Type*} [MeasurableSpace Time] {τ : Measure Time}

/-- Bounded time traces with a continuous price multiplier act on
square-integrable time and price states. -/
theorem norm_mixedContinuousBandScalarMul_le
    (b : Lp C(α,ℝ) ⊤ τ) (u : Lp (Lp X 2 μ) 2 τ) :
    ‖bochnerBilinearMixed continuousBandScalarMul b u‖ ≤ ‖b‖*‖u‖ := by
  simpa only [one_mul] using norm_bochnerBilinearMixed_le continuousBandScalarMul
    zero_le_one (fun v z => by simpa only [one_mul] using norm_continuousBandScalarMul_le v z) b u

/-- At the highest scalar price order the scalar can use the time and
price square norms while the state uses both supremum norms. -/
theorem norm_mixedContinuousBandVectorMul_le
    (u : Lp C(α,X) ⊤ τ) (b : Lp (Lp ℝ 2 μ) 2 τ) :
    ‖bochnerBilinearMixed continuousBandVectorMul u b‖ ≤ ‖u‖*‖b‖ := by
  simpa only [one_mul] using norm_bochnerBilinearMixed_le continuousBandVectorMul
    zero_le_one (fun v z => by simpa only [one_mul] using norm_continuousBandVectorMul_le v z) u b

/-- Reversing the time roles controls a bounded-time scalar measured in
the price square norm against a state square-integrable in time and
continuous on the price band. -/
theorem norm_mixedContinuousBandVectorMul_flip_le
    (b : Lp (Lp ℝ 2 μ) ⊤ τ) (u : Lp C(α,X) 2 τ) :
    ‖bochnerBilinearMixed continuousBandVectorMul.flip b u‖ ≤ ‖b‖*‖u‖ := by
  simpa only [one_mul] using norm_bochnerBilinearMixed_le (continuousBandVectorMul (μ := μ) (X := X)).flip
    zero_le_one (fun z v => by
      change ‖continuousBandVectorMul v z‖ ≤ 1*‖z‖*‖v‖
      rw [one_mul,mul_comm ‖z‖]
      exact norm_continuousBandVectorMul_le v z) b u

end DufetelleMath.Analysis
