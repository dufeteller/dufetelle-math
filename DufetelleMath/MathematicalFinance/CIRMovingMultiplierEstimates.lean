/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPriceJets
import DufetelleMath.MathematicalFinance.CIRBoundedSurfaceRegularity

/-! Uniform multiplier estimates for translations over all bands, weights and time restrictions. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι Θ : Type*} [TopologicalSpace Θ] {n : ℕ}
local notation "X" => BoundedContinuousFunction (Θ × ℝ) ℝ

theorem exists_uniformBoundedSurfaceJets (f : ι → Θ → ℝ → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, CIRBoundedPriceDerivatives n C (f i)) :
    ∃ b : ι → ℝ → X, HasUniformRealJets n b ∧
      ∀ i h t x, b i h (t,x) = f i t (x+h) := by
  choose b hb h using fun i => (hf i).exists_shift hc
  refine ⟨b,⟨fun i => (h i).1,C,hc,?_⟩,hb⟩
  intro i k hk
  rw [mul_one]
  exact (h i).2 k hk

variable (μ : ι → Measure (ℝ × ℝ)) (τ : ι → Measure ℝ) (e : ι → ℝ → Θ)
local notation "H[" i "]" => (Lp ℝ 2 (μ i) : Type)

theorem hasTimeOperatorJets_of_translatedPrice (he : ∀ i, Continuous (e i))
    (f : ι → Θ → ℝ → ℝ) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, CIRBoundedPriceDerivatives n C (f i))
    (M : ∀ i, ℝ → ℝ → H[i] →L[ℝ] H[i])
    (hm : ∀ i h t u, M i h t u =ᵐ[μ i] fun z => f i (e i t) (z.1+h) * u z) :
    HasTimeOperatorJets τ n M := by
  obtain ⟨b,hb,e'⟩ := exists_uniformBoundedSurfaceJets f hc hf
  refine hasTimeOperatorJets_of_priceMultiplier μ τ e he b hb M ?_
  intro i h t u
  filter_upwards [hm i h t u] with z hz
  rw [hz,e']

end DufetelleMath.MathematicalFinance
