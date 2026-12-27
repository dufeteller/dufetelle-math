/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.OriginalWholeSpaceFluxCore
import Foundations.MeasureTheory.MarginalConvergence

/-! Almost-everywhere convergence of the actual conditional moments
of the selected approximation. -/

open MeasureTheory Set Filter
open scoped Topology

set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {S : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- A further subsequence of the selected existence family has the
conditional-moment convergence needed in Lemma 15.3. The quotient uses
the actual marginal of each approximate density and converges to the
completed moment of the same selected limit. -/
theorem exists_conditional_moment_ae_subsequence
    (H : WholeSpaceFluxCore S) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) :
    let P := fun n => d.periodicEntropyFamilyDensity hT lam hlam μ₀ (S.subsequence n)
    let V := fun n => originalVarianceApproximation d.T (S.subsequence n) d.ell
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure ℝ)),
        Tendsto (fun n => wholeSpaceFactorIntegral (fun z => V (k n) z * P (k n) z) w /
            wholeSpaceFactorIntegral (P (k n)) w)
          atTop (𝓝 (d.wholeSpaceConditionalMoment S.density w)) := by
  intro P V
  let q := wholeSpaceFactorIntegral S.density
  let A := wholeSpaceFactorIntegral (fun w => Real.exp (d.ell w) * S.density w)
  let qn := fun n => wholeSpaceFactorIntegral (P n)
  let An := fun n => wholeSpaceFactorIntegral (fun w => V n w * P n w)
  obtain ⟨hq, hA, hqL, hAL⟩ := d.periodicEntropyFamily_marginal_moment_tendsto
    hT lam hlampos μ₀ hi₀ S.subsequence S.strictMono S.density S.integrable S.strong_density
  have hqn (n : ℕ) : Integrable (qn n) ((compactTimeMeasure d.T).prod (volume : Measure ℝ)) :=
    wholeSpaceFactorIntegral_integrable d.T _ (d.periodicEntropyFamilyDensity_integrable
      hT lam hlam μ₀ (S.subsequence n))
  have hAn (n : ℕ) : Integrable (An n) ((compactTimeMeasure d.T).prod (volume : Measure ℝ)) := by
    have hw := (d.periodicEntropyFamily_weighted_products_tendsto hT lam hlampos μ₀ hi₀
      S.subsequence S.strictMono S.density S.integrable S.strong_density 0 1).2.1 n
    have hid (z : ℝ × (ℝ × ℝ)) := (d.centeredPrimitiveWeight_identification (S.subsequence n) z).1
    change Integrable (fun w => (d.centeredPrimitiveWeight 0 (S.subsequence n) w)^1 * P n w) _ at hw
    simp only [pow_one, hid] at hw
    exact wholeSpaceFactorIntegral_integrable d.T _ hw
  obtain ⟨k₁, hk₁, hqa⟩ := exists_subsequence_ae_of_L1 qn q hqn hq hqL
  obtain ⟨k₂, hk₂, hAa⟩ :=
    exists_subsequence_ae_of_L1 (fun n => An (k₁ n)) A (fun n => hAn (k₁ n)) hA
      (hAL.comp hk₁.tendsto_atTop)
  refine ⟨k₁ ∘ k₂, hk₁.comp hk₂, ?_⟩
  filter_upwards [hqa, hAa, H.marginal_positive, H.conditional_identification] with w hqa hAa hw hM
  rw [hM]
  exact hAa.div (hqa.comp hk₂.tendsto_atTop) hw.ne'

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
