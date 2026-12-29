/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMultiplierEstimates
import Foundations.Analysis.TimeOperatorJetAlgebra
import DufetelleMath.MathematicalFinance.CIRMovingShiftCoefficients

/-! Uniform price derivatives of the corrected band score and of its time action. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι Θ : Type*} [MetricSpace Θ] {n : ℕ}
local notation "X" => BoundedContinuousFunction (Θ × ℝ) ℝ

theorem exists_uniformBandScoreJets (j : ι → ℝ) (n : ℕ) :
    ∃ b : ι → ℝ → X, HasUniformRealJets n b ∧
      ∀ i h t x, b i h (t,x) = cirPriceBandScore (j i) (x+h) := by
  obtain ⟨C,hc,h⟩ := exists_norm_iteratedDeriv_cirPriceBandScore_le (n+1)
  refine exists_uniformBoundedSurfaceJets (fun i (_ : Θ) => cirPriceBandScore (j i)) hc ?_
  intro i
  refine cirBoundedPriceDerivatives_of_pointwise _ hc (fun _ => continuous_const) ?_
    (fun k hk _ => h k hk (j i))
  intro k hk t
  exact (contDiff_cirPriceBandScore (j i)).differentiable_iteratedDeriv k (by simp)

variable (μ : ι → Measure (ℝ × ℝ)) (τ : ι → Measure ℝ) (e : ι → ℝ → Θ)
local notation "H[" i "]" => (Lp ℝ 2 (μ i) : Type)

theorem hasTimeOperatorJets_of_correctedScore (he : ∀ i, Continuous (e i))
    (j : ι → ℝ) (f : ι → Θ → ℝ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i, CIRBoundedPriceDerivatives n C (f i))
    (M : ∀ i, ℝ → ℝ → H[i] →L[ℝ] H[i])
    (hm : ∀ i h t u, M i h t u =ᵐ[μ i] fun z =>
      (f i (e i t) (z.1+h) + (cirPriceBandScore (j i) z.1 - cirPriceBandScore (j i) (z.1+h))) * u z) :
    HasTimeOperatorJets τ n M := by
  obtain ⟨a,ha,ea⟩ := exists_uniformBoundedSurfaceJets f hc hf
  obtain ⟨b,hb,eb⟩ := exists_uniformBandScoreJets (Θ := Θ) j n
  have hj := ha.add ((HasUniformRealJets.freeze hb).sub hb)
  refine hasTimeOperatorJets_of_priceMultiplier μ τ e he _ hj M ?_
  intro i h t u
  filter_upwards [hm i h t u] with z hz
  change M i h t u z =
    (a i h (e i t,z.1) + (b i 0 (e i t,z.1) - b i h (e i t,z.1))) * u z
  rw [hz,ea,eb,eb,add_zero]

end DufetelleMath.MathematicalFinance
