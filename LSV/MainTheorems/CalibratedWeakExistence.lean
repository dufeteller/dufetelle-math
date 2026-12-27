/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ConditionalScaling
import LSV.Classical.OriginalCalibratedWeakExistence
import LSV.Classical.OriginalPositivePriceMarginal

/-!
# Calibrated weak existence

The real-factor G0 existence theorems in this module include a strictly
positive log-price density at every positive time on the constructed
canonical path law. The module also proves invariance of the calibrated
variance under deterministic positive time scaling.
-/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}
    {H : WholeSpaceGeneratorFluxes C} {S : C.OriginalSDEPathLaw H}

/-- The first-coordinate marginal of the canonical SDE path law has a Borel
density that is strictly positive at every price and every positive time. -/
theorem OriginalSDEPathLaw.exists_positive_price_density
    (S : C.OriginalSDEPathLaw H)
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t, x)) (fun x => D (t, x)) ∧
      HasWeakScalarDerivative (fun x => D (t, x)) (fun x => DD (t, x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t, x))) :
    ∃ q : ℝ × ℝ → ℝ, Measurable q ∧
      (∀ t ∈ Ioc 0 d.T, ∀ x, 0 < q (t, x)) ∧
      (∀ t ∈ Ioc 0 d.T,
        ((planarPathMarginal d.T hT.le S.covarianceLaw.pathLaw t).map Prod.fst : Measure ℝ) =
          volume.withDensity (fun x => ENNReal.ofReal (q (t, x)))) := by
  obtain ⟨q, hqm, hqpos, hq⟩ := C.exists_positive_price_density K hK D DD hDm hDDm hb hsec hc
  refine ⟨q, hqm, hqpos, ?_⟩
  intro t ht
  rw [S.covarianceLaw.marginals ⟨t, ht.1.le, ht.2⟩]
  exact hq t ht

/-- On the same canonical path law, positive Borel time scaling preserves the
conditional expectation identification and the exact effective variance.
The integrability assertions are at individual times in a full-measure
time set. -/
theorem CalibratedSDEConclusions.rescale_conditional_variance
    (h : C.CalibratedSDEConclusions H S) (c : ℝ → ℝ)
    (hcm : Measurable c) (hc : ∀ t, 0 < c t) :
    let M := fun tx : ℝ × ℝ => c tx.1 * d.wholeSpaceConditionalMoment C.density tx
    let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := S.covarianceLaw.pathLaw
    let Z := fun (t : ℝ) (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) => u (scalarTimeClamp d.T hT.le t)
    Measurable M ∧ (∀ tx, 0 < M tx) ∧
      (∀ᵐ t ∂compactTimeMeasure d.T,
        Integrable (fun u => c t * Real.exp (d.ell (t, Z t u))) μ ∧
        Integrable (fun u => M (t, (Z t u).1)) μ ∧
        (fun u => M (t, (Z t u).1)) =ᵐ[μ]
          μ[fun u => c t * Real.exp (d.ell (t, Z t u)) |
            MeasurableSpace.comap (fun u => (Z t u).1) inferInstance]) ∧
      ∀ w : ℝ × (ℝ × ℝ),
        d.a (w.1, w.2.1) * (c w.1 * Real.exp (d.ell w)) / M (w.1, w.2.1) =
          d.wholeSpaceEffectiveVariance C.density w := by
  dsimp only
  refine ⟨(hcm.comp measurable_fst).mul h.2.1, fun tx => mul_pos (hc tx.1) (h.2.2.1 tx),
    ?_, ?_⟩
  · exact (Calibration.conditional_moment_time_scale _ _ _ _ _ c hc h.2.2.2.1).1
  · intro w
    unfold wholeSpaceEffectiveVariance
    rw [mul_left_comm (d.a (w.1, w.2.1)) (c w.1)]
    exact mul_div_mul_left _ _ (hc w.1).ne'

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

namespace LSV.OriginalLSVCoefficientValues

namespace WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}
    {H : WholeSpaceGeneratorFluxes C}

/-- The log-price marginals of the canonical SDE law admit one jointly Borel
version of their densities, strictly positive at every positive time and
at every log-price. -/
def OriginalSDEPathLaw.HasPositiveLogPriceDensity (S : C.OriginalSDEPathLaw H) : Prop :=
  ∃ q : ℝ × ℝ → ℝ, Measurable q ∧
    (∀ t ∈ Ioc 0 d.T, ∀ x, 0 < q (t, x)) ∧
    (∀ t ∈ Ioc 0 d.T,
      ((planarPathMarginal d.T hT.le S.covarianceLaw.pathLaw t).map Prod.fst : Measure ℝ) =
        volume.withDensity (fun x => ENNReal.ofReal (q (t, x))))

end WholeSpaceDensityCurve

/-- Calibrated weak existence for G0 with a general initial law. The same
canonical path law has a jointly Borel, strictly positive log-price density
at every positive time. -/
theorem calibrated_weak_existence
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 < lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (hp₀ : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t, x)) (fun x => D (t, x)) ∧
      HasWeakScalarDerivative (fun x => D (t, x)) (fun x => DD (t, x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t, x))) :
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      ∃ H : WholeSpaceGeneratorFluxes C, ∃ S : C.OriginalSDEPathLaw H,
        C.CalibratedSDEConclusions H S ∧ S.HasPositiveLogPriceDensity := by
  obtain ⟨C, H, S, hS⟩ := d.original_calibrated_weak_existence hT lam hlam μ₀ hi₀ hp₀
    h K hK D DD hDm hDDm hb hsec hc
  exact ⟨C, H, S, hS, S.exists_positive_price_density K hK D DD hDm hDDm hb hsec hc⟩

/-- Calibrated weak existence for G0 from a deterministic initial state,
with strictly positive log-price densities on the same canonical path law
at all positive times. -/
theorem calibrated_weak_existence_point
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) (z₀ : ℝ × ℝ)
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t, x)) (fun x => D (t, x)) ∧
      HasWeakScalarDerivative (fun x => D (t, x)) (fun x => DD (t, x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t, x))) :
    ∃ C : d.WholeSpaceDensityCurve hT 1 (by norm_num)
        (⟨Measure.dirac z₀, by infer_instance⟩ : ProbabilityMeasure (ℝ × ℝ)),
      ∃ H : WholeSpaceGeneratorFluxes C, ∃ S : C.OriginalSDEPathLaw H,
        C.CalibratedSDEConclusions H S ∧ S.HasPositiveLogPriceDensity := by
  obtain ⟨C, H, S, hS⟩ := d.original_calibrated_weak_existence_point hT z₀
    h K hK D DD hDm hDDm hb hsec hc
  exact ⟨C, H, S, hS, S.exists_positive_price_density K hK D DD hDm hDDm hb hsec hc⟩

end LSV.OriginalLSVCoefficientValues
