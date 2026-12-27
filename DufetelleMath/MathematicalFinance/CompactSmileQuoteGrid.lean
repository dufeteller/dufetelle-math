/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ScoredPutGrid
import DufetelleMath.MathematicalFinance.ScoredCompactPayoffPutStrip

/-! From invertible compact smile directions to individual traded strikes in each zone. -/

open Filter Function InnerProductSpace MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
local notation "H" => EuclideanSpace ℝ ι

/-- Given the scored Jacobian of compact spot payoffs, one can replace
each payoff with a scored put from its own quoted grid. The spectral
mesh bound uses the absolute integral of its second derivative. -/
theorem exists_individualPuts_of_compactSmileJacobian (μ : ι → Measure Ω) [∀ i, SFinite (μ i)]
    (spot : ι → Ω → ℝ) (score : ι → Ω → H) (f : ι → ℝ → ℝ) (zone : ι → Set ℝ)
    (hs : ∀ i, Measurable (spot i)) (hspot : ∀ i, ∀ᵐ ω ∂μ i, 0 ≤ spot i ω)
    (hscore : ∀ i, Integrable (score i) (μ i))
    (hf : ∀ i, Differentiable ℝ (f i)) (hf' : ∀ i, Differentiable ℝ (deriv (f i)))
    (hf'' : ∀ i, Continuous (deriv (deriv (f i)))) (hfC : ∀ i, HasCompactSupport (f i))
    (hfZone : ∀ i, tsupport (f i) ⊆ zone i)
    {n : ι → ℕ} (default : ∀ i, Fin (n i)) (grid : ∀ i, Fin (n i) → ℝ)
    (hZone : ∀ i j, grid i j ∈ zone i)
    (A : H ≃L[ℝ] H) {d L : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hScoreBound : ∀ i, (∫ ω, ‖score i ω‖ ∂μ i) ≤ L)
    (hCover : ∀ i k, k ∈ zone i → ∃ j, |grid i j-k| ≤ d)
    (hA : ∀ i x, A x i = ⟪(∫ ω, f i (spot i ω) • score i ω ∂μ i),x⟫_ℝ)
    (hGrid : ‖A.symm.toContinuousLinearMap‖*
      (d*L*Real.sqrt (∑ i, (∫ k, |deriv (deriv (f i)) k|)^2)) < 1) :
    ∃ k : ∀ i, Fin (n i), (∀ i, grid i (k i) ∈ zone i) ∧
      (Matrix.of fun i j => scoredPutStrikeRow (μ := μ i) (spot i) (score i) (grid i (k i)) j).det ≠ 0 := by
  let w (i : ι) := deriv (deriv (f i))
  have hw (i : ι) : Integrable (w i) volume := (hf'' i).integrable_of_hasCompactSupport (hfC i).deriv.deriv
  have hwZone (i : ι) : tsupport (w i) ⊆ zone i :=
    tsupport_deriv_subset.trans (tsupport_deriv_subset.trans (hfZone i))
  have hCover' (i : ι) : ∀ᵐ k ∂volume, w i k ≠ 0 → ∃ j, |grid i j-k| ≤ d :=
    ae_of_all _ fun k hk => hCover i k (hwZone i (subset_closure hk))
  have hA' (i : ι) (x : H) : A x i = ⟪(∫ k,
      w i k • scoredPutStrikeRow (μ := μ i) (spot i) (score i) k),x⟫_ℝ :=
    (hA i x).trans (congrArg (fun r : H => ⟪r,x⟫_ℝ)
      (scoredCompactPayoff_eq_putStrip (hf i) (hf' i) (hf'' i) (hfC i) (hs i) (hspot i) (hscore i)))
  obtain ⟨sel,hsel⟩ := exists_scoredPutGrid_det_ne_zero μ volume spot score w hs hspot hscore hw
    default grid A hd hL hScoreBound hCover' hA' hGrid
  exact ⟨sel,fun i => hZone i (sel i),hsel⟩

end DufetelleMath.MathematicalFinance
