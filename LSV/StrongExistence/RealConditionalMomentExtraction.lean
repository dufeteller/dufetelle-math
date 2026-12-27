/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalConditionalMomentConvergence
import LSV.StrongExistence.CanonicalInverseVarianceBudget
import LSV.StrongExistence.PeriodicScalarStripLower

/-! The real-profile extraction retains the lower bound and both
primitive budgets on the exact moment-convergence subsequence. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {S : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- A tail of the exact selected subsequence suffices for the price
minorant and preserves convergence of its true variance quotient. -/
theorem exists_conditional_moment_strip_extraction
    (H : WholeSpaceFluxCore S) (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (β δ R : ℝ) (hβ : 1 < β) (hδ : 0 < δ) (hδT : δ < d.T) (hR : 0 ≤ R) :
    let E := d.periodicEntropyFamily hT lam hlam μ₀
    let p := fun n => d.periodicEntropyFamilyDensity hT lam hlam μ₀ n
    let V := fun n => originalVarianceApproximation d.T n d.ell
    ∃ (s : ℕ → ℕ) (c B : ℝ) (J : ℝ≥0∞), StrictMono s ∧ 0 < c ∧ 0 ≤ B ∧ J ≠ ∞ ∧
      (∀ i, let n := S.subsequence (s i)
        R+1 ≤ driftTorusRadius n ∧
        (∫ t in δ..d.T, (E.dissipation n).timeEnergy t) ≤ B ∧
        (∀ᵐ t ∂compactTimeMeasure d.T,
          (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (p n (t,z)) *
            ENNReal.ofReal |(V n (t,z))⁻¹| ^β) ≤ J) ∧
        (∀ᵐ t ∂volume.restrict (Ioc δ d.T), ∀ᵐ x ∂volume.restrict (Icc (-R) R),
          c ≤ wholeSpaceFactorIntegral (p n) (t,x))) ∧
      (∀ᵐ tx ∂((compactTimeMeasure d.T).prod (volume : Measure ℝ)),
        Tendsto (fun i => let n := S.subsequence (s i)
          wholeSpaceFactorIntegral (fun w => V n w*p n w) tx / wholeSpaceFactorIntegral (p n) tx)
          atTop (𝓝 (d.wholeSpaceConditionalMoment S.density tx))) := by
  intro E p V
  obtain ⟨_,_,B,_,_,hB,hE⟩ := d.periodicEntropyFamily_uniform_entropy hT lam hlampos μ₀ hi₀ h
    K hK D DD hD hDD hb hsec δ hδ hδT
  obtain ⟨J,hJ,hInv⟩ := d.periodicEntropyFamily_inverse_variance_timewise hT lam hlampos μ₀ hi₀
    β (by linarith)
  obtain ⟨c,hc₀,hLow⟩ := d.scalarClassicalDensity_centered_strip_lower hT lam hlam μ₀ D DD K hK
    hD hDD hb hsec hc δ R hδ hR
  obtain ⟨s,hs,hconv⟩ := exists_conditional_moment_ae_subsequence H hlampos hi₀
  have hn : Tendsto (S.subsequence ∘ s) atTop atTop := S.strictMono.tendsto_atTop.comp hs.tendsto_atTop
  have hlarge : ∀ᶠ n in atTop, R+1 ≤ driftTorusRadius n := by
    obtain ⟨N,hN⟩ := exists_nat_ge (R+1)
    exact (eventually_ge_atTop N).mono (fun n hn =>
      hN.trans ((Nat.cast_le.mpr hn).trans (by unfold driftTorusRadius; linarith)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hn.eventually (hLow.and hlarge))
  let shift := fun i : ℕ => i+N
  have hshift : StrictMono shift := fun _ _ hab => Nat.add_lt_add_right hab _
  refine ⟨s ∘ shift,c,B,J,hs.comp hshift,hc₀,hB,hJ,?_,?_⟩
  · intro i
    have hh := hN (shift i) (by dsimp only [shift]; omega)
    have hcell : R ≤ driftTorusRadius (S.subsequence (s (shift i))) :=
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans hh.2
    exact ⟨hh.2,(hE (S.subsequence (s (shift i)))).choose_spec.choose_spec.2.2.2.2.2.2.2,
      hInv (S.subsequence (s (shift i))),
      d.periodicEntropyFamily_marginal_lower_of_scalar hT lam hlam μ₀ _ hδ hcell hh.1⟩
  · exact hconv.mono (fun _ hx => hx.comp hshift.tendsto_atTop)

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
