/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FirstConditional

/-!
# Joint approximation with one initial moment, Section 7.7
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)


/-- Simultaneous narrow extraction and tail control before passage through
the nonlinear conditional coefficients. No spatial continuity of ρ is used. -/
theorem approximate (D : Market) (P : Parameters)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∃ (F : ∀ n, Step D P μ n) (L : Narrow F),
      (∀ t ∈ Icc 0 D.T, (L.law t).map Prod.fst = (D.target P).prices μ t ∧
        Tendsto (fun n => ((F n).law t).map Prod.snd) atTop (𝓝 ((L.law t).map Prod.snd))) ∧
      (∀ t ∈ Ioc 0 D.T, ∀ᵐ z ∂(L.law t : Measure (ℝ × ℝ)), 0 < z.2) ∧
      ∀ ε > (0:ℝ), ∀ᶠ r : ℝ in atTop, ∀ n,
        (∀ t ∈ Icc 0 D.T, (∫ y, largePart r y ∂(F n).factor t) < ε) ∧
        (∫ z, largePart r ((F n).M z) ∂base D P μ) ≤ ε := by
  obtain ⟨F⟩ := steps D P hx hy
  obtain ⟨L⟩ := extract F hy hi
  refine ⟨F,L,fun _ ht => ⟨L.price ht,L.projected_limit hi ht⟩,fun _ ht => L.positive ht,?_⟩
  intro ε hε
  filter_upwards [Step.estimate_thirty_seven D P hy hi hε,Step.mean_tails D P hy hi hε]
    with r h₁ h₂
  exact fun n => ⟨h₁ n (F n),h₂ n (F n)⟩


end FirstMoment

end
end LSV.Calibration.CIR
