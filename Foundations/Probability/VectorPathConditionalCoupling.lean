/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.ConditionalDuplicationTransport
import Foundations.Probability.RelativeCompletion
import Foundations.Probability.VectorFutureIndependence

/-! Lift source compatibility to the fixed global coupling of two continuous paths. -/

open MeasureTheory ProbabilityTheory Set
open scoped Topology
set_option autoImplicit false

namespace LSV

variable {Ω E : Type*} [MeasurableSpace E]
  {T : ℝ}

/-- The two stopped solution paths and the stopped input have no information
about future increments under the global duplication law. Source independence
and source measurability in `𝒢` suffice. -/
theorem vectorPath_duplicate_future_indep
    (𝒢 : MeasurableSpace Ω) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Icc (0 : ℝ) T)
    (I : Ω → E × VectorPath T) (X : Ω → VectorPath T)
    (hI : Measurable I) (hX : Measurable X)
    (hPast : Measurable[𝒢] (fun ω => (vectorInputPastFutureEquiv t (I ω)).1))
    (hXpast : Measurable[𝒢] (fun ω => vectorPathStop t (X ω)))
    (hind : Indep 𝒢 (MeasurableSpace.comap
      (fun ω => (vectorInputPastFutureEquiv t (I ω)).2) inferInstance) μ) :
    (fun w : (E × VectorPath T) × (VectorPath T × VectorPath T) =>
      ((vectorInputPastFutureEquiv t w.1).1,
        (vectorPathStop t w.2.1, vectorPathStop t w.2.2)))
      ⟂ᵢ[duplicateLaw (μ.map I) (condDistrib X I μ)]
      (fun w => (vectorInputPastFutureEquiv t w.1).2) := by
  apply source_duplicate_indep_of_input_equiv μ I X hI hX (vectorInputPastFutureEquiv t)
    (vectorPathStop t) (continuous_vectorPathStop t).measurable
  apply (IndepFun_iff _ _ μ).2
  intro a b ha hb
  exact (Indep_iff _ _ μ).1 hind a b ((hPast.prodMk hXpast).comap_le _ ha) hb

/-- Transport full vector future independence to the completed joint past of
both copies, on one global law of the initial state, noise and solutions. -/
theorem vectorPath_duplicate_future_indep_completed [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) T → Ω → ℝ × ℝ) (hW : ∀ u, Measurable[ℱ u] (W u))
    (hind : ∀ s u, s ≤ u → Indep (ℱ s)
      (MeasurableSpace.comap (fun ω => W u ω - W s ω) inferInstance) μ)
    (I : Ω → E × VectorPath T) (X : Ω → VectorPath T)
    (hI : Measurable I) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂μ, ∀ u, (I ω).2 u = W u ω)
    (t : Icc (0 : ℝ) T)
    (hPast : Measurable[ℱ t] (fun ω => (vectorInputPastFutureEquiv t (I ω)).1))
    (hXpast : Measurable[ℱ t] (fun ω => vectorPathStop t (X ω))) :
    let R := duplicateLaw (μ.map I) (condDistrib X I μ)
    let past : (E × VectorPath T) × (VectorPath T × VectorPath T) →
        (E × PastVectorPaths t) × (VectorPath T × VectorPath T) :=
      fun w => ((vectorInputPastFutureEquiv t w.1).1,
        (vectorPathStop t w.2.1, vectorPathStop t w.2.2))
    let future : (E × VectorPath T) × (VectorPath T × VectorPath T) → FutureVectorPaths t :=
      fun w => (vectorInputPastFutureEquiv t w.1).2
    Indep (relativeAeSigma R (MeasurableSpace.comap past inferInstance))
      (MeasurableSpace.comap future inferInstance) R := by
  dsimp only
  apply indep_relativeAeSigma_left
  apply (IndepFun_iff_Indep _ _ _).1
  apply vectorPath_duplicate_future_indep (ℱ t) μ t I X hI hX hPast hXpast
  exact indep_vector_future_path μ ℱ W hW hind t (fun ω => (I ω).2) hB

end LSV
