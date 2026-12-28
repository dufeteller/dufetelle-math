/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CompactSmileIndividualPuts
import DufetelleMath.MathematicalFinance.FullRankPutQuoteChart

/-! From compact scored payoffs to an individual-put recalibration chart. -/

open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
local notation "H" => EuclideanSpace ℝ ι

/-- The scored Jacobian of compact payoffs selects one put per zone.
If individual quote vectors have the stated derivatives, the selected
put vector is a local coordinate and prices have the inverse sensitivity. -/
theorem exists_individualPutQuoteChart_of_compactSmileJacobian (μ : ι → Measure Ω) [∀ i, SFinite (μ i)]
    (spot : ι → Ω → ℝ) (score : ι → Ω → H) (f : ι → ℝ → ℝ) (zone : ι → Set ℝ)
    (hs : ∀ i, Measurable (spot i)) (hspot : ∀ i, ∀ᵐ v ∂μ i, 0 ≤ spot i v)
    (hscore : ∀ i, Integrable (score i) (μ i))
    (hf : ∀ i, Differentiable ℝ (f i)) (hf' : ∀ i, Differentiable ℝ (deriv (f i)))
    (hf'' : ∀ i, Continuous (deriv (deriv (f i)))) (hfC : ∀ i, HasCompactSupport (f i))
    (hfZone : ∀ i, tsupport (f i) ⊆ zone i)
    (hb : ∀ i, Bornology.IsBounded (zone i)) (hn : ∀ i, (zone i).Nonempty)
    (A : H ≃L[ℝ] H) {L : ℝ} (hL : 0 ≤ L) (hScoreBound : ∀ i, (∫ v, ‖score i v‖ ∂μ i) ≤ L)
    (hA : ∀ i x, A x i = ⟪(∫ v, f i (spot i v) • score i v ∂μ i),x⟫_ℝ)
    (Q : (ι → ℝ) → H → H) (J : (ι → ℝ) → H →L[ℝ] H)
    (hQ : ∀ strike, (∀ i, strike i ∈ zone i) → ContDiffAt ℝ 1 (Q strike) 0)
    (hD : ∀ strike, (∀ i, strike i ∈ zone i) → HasFDerivAt (Q strike) (J strike) 0)
    (hScore : ∀ strike, (∀ i, strike i ∈ zone i) → ∀ i x,
      J strike x i = ⟪scoredPutStrikeRow (μ := μ i) (spot i) (score i) (strike i),x⟫_ℝ)
    (P : H → ℝ) (p : H →L[ℝ] ℝ) (hP : HasFDerivAt P p 0) :
    ∃ (strike : ι → ℝ) (C : OpenPartialHomeomorph H H) (E : H ≃L[ℝ] H),
      (∀ i, strike i ∈ zone i) ∧ (C : H → H) = Q strike ∧ 0 ∈ C.source ∧
      Q strike 0 ∈ C.target ∧ E.toContinuousLinearMap = J strike ∧ ContDiffAt ℝ 1 C.symm (Q strike 0) ∧
      HasFDerivAt (fun z => P (C.symm z)) (p.comp E.symm.toContinuousLinearMap) (Q strike 0) := by
  obtain ⟨strike,hZone,hRank⟩ := exists_individualPuts_in_zones_of_compactSmileJacobian μ spot score f zone
    hs hspot hscore hf hf' hf'' hfC hfZone hb hn A hL hScoreBound hA
  obtain ⟨C,E,hCQ,hSource,hTarget,hE,hDiff,hRisk⟩ := exists_scoredPutQuoteChart_of_det_ne_zero μ spot score
    strike (Q strike) P (J strike) p (hQ strike hZone) (hD strike hZone) hP (hScore strike hZone) hRank
  exact ⟨strike,C,E,hZone,hCQ,hSource,hTarget,hE,hDiff,hRisk⟩

end DufetelleMath.MathematicalFinance
