/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.StrongTimeScore
import LSV.Calibration.CIR.ReferenceSpatial

/-!
# Corollary 1 with a bounded weak second spatial derivative
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

variable {μ : ProbabilityMeasure (ℝ × ℝ)}

theorem strong_second.{u} (D : Market) (P : Parameters) {K : ℝ≥0} (hr : D.Spatial K)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (ha : Fisher.SpatialSecond D.T D.a)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ (φ : ℕ → smoothCompactTests), V5.Tests.Core φ ∧
      ∃ F : Sequence D P μ φ, F.U.mode = .plain ∧ F.m = m ∧
        ∃ h : F.Limit, ∃ Q, h.WeakSolution Q ∧
          RootEnergy D P F.q.q h.p m .plain F.K ∧ StripEnergy D P F.q.q h.p .plain ∧
          ∀ c : Convention D, Sequence.Limit.Unique.{u} h Q c ∧
            Sequence.Limit.StronglyRealizable.{u} h Q c := by
  obtain ⟨_,q,hq⟩ := (D.target P).scalar_proposition μ
  obtain ⟨_,hβ⟩ := Fisher.spatial_score (D.target P) q hq.equation ha
  exact strong_time_score.{u} D P hr hx hy hi hβ hm

end
end LSV.Calibration.CIR
