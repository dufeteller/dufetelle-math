/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DominatedHolomorphicIntegral

/-! Separate holomorphy after averaging over a common integrable envelope. -/

open Filter MeasureTheory Metric Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Two complex slices stay holomorphic after averaging if both use
a single integrable envelope on the whole bidisk. -/
theorem separatelyAnalyticOnNhd_integral_of_dominated_bidisk
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : ℂ} {R : ℝ} {F : ℂ → ℂ → Ω → ℂ}
    (hMeas : ∀ a b, AEStronglyMeasurable (F a b) μ)
    (hDiff : ∀ᵐ ω ∂μ,
      (∀ b ∈ ball c R, DifferentiableOn ℂ (fun a => F a b ω) (ball c R)) ∧
      (∀ a ∈ ball c R, DifferentiableOn ℂ (fun b => F a b ω) (ball c R)))
    {B : Ω → ℝ} (hB : Integrable B μ)
    (hBound : ∀ᵐ ω ∂μ, ∀ a ∈ ball c R, ∀ b ∈ ball c R, ‖F a b ω‖ ≤ B ω) :
    (∀ b ∈ ball c R, AnalyticOnNhd ℂ (fun a => ∫ ω, F a b ω ∂μ) (ball c R)) ∧
    (∀ a ∈ ball c R, AnalyticOnNhd ℂ (fun b => ∫ ω, F a b ω ∂μ) (ball c R)) := by
  constructor
  · intro b hb
    exact analyticOnNhd_integral_of_dominated_ball (fun a => hMeas a b)
      (hDiff.mono fun _ hw => hw.1 b hb) hB (hBound.mono fun _ hw a ha => hw a ha b hb)
  · intro a ha
    exact analyticOnNhd_integral_of_dominated_ball (hMeas a)
      (hDiff.mono fun _ hw => hw.2 a ha) hB (hBound.mono fun _ hw b hb => hw a ha b hb)

end DufetelleMath.Analysis
