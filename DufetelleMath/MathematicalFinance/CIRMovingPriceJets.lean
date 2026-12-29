/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPriceAction
import Foundations.Analysis.TimeOperatorJets

/-! Transfer uniform derivative bounds for price coefficients to Bochner multipliers across all centers and initial horizons. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι Θ : Type*} [TopologicalSpace Θ] (μ : ι → Measure (ℝ × ℝ))
  (τ : ι → Measure ℝ) (e : ι → ℝ → Θ)
local notation "X" => BoundedContinuousFunction (Θ × ℝ) ℝ
local notation "H[" i "]" => (Lp ℝ 2 (μ i) : Type)

/-- No time continuity in the supremum norm over the unbounded price axis is required. -/
theorem hasTimeOperatorJets_cirMovingPriceAction (he : ∀ i, Continuous (e i))
    {n : ℕ} (a : ι → ℝ → X) (ha : HasUniformRealJets n a) :
    HasTimeOperatorJets τ n (fun i h t => cirMovingPriceAction (μ i) (a i h) (e i t)) := by
  let L := fun i => Classical.choose (exists_cirMovingTimeMultiplier (μ i) (τ i) (e i) (he i))
  have hl (i : ι) := Classical.choose_spec (exists_cirMovingTimeMultiplier (μ i) (τ i) (e i) (he i))
  have hj := hasUniformRealJets_const n L zero_le_one (fun i => (hl i).1)
  exact ⟨_,HasUniformRealJets.apply hj ha,fun i h u => (hl i).2 (a i h) u⟩

theorem hasTimeOperatorJets_of_priceMultiplier (he : ∀ i, Continuous (e i))
    {n : ℕ} (a : ι → ℝ → X) (ha : HasUniformRealJets n a)
    (M : ∀ i, ℝ → ℝ → H[i] →L[ℝ] H[i])
    (hm : ∀ i h t u, M i h t u =ᵐ[μ i] fun z => a i h (e i t,z.1) * u z) :
    HasTimeOperatorJets τ n M := by
  refine (hasTimeOperatorJets_cirMovingPriceAction μ τ e he a ha).congr ?_
  intro i h t u
  exact Lp.ext ((cirMovingPriceAction_ae (μ i) (a i h) (e i t) u).trans (hm i h t u).symm)

end DufetelleMath.MathematicalFinance
