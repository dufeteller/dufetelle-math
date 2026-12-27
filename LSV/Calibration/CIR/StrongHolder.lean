/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.HolderCriterion
import LSV.Calibration.CIR.StrongFlux

/-!
# Strong calibration without a Feller condition for a Hölder spatial derivative
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


variable {μ : ProbabilityMeasure (ℝ × ℝ)}

/-- Theorem 2(ii). The common Hölder constant is required only almost everywhere
in time. The exponent in the weighted root estimate is chosen by the proof. -/
theorem strong_holder.{u} (D : Market) (P : Parameters) {K : ℝ≥0} (hr : D.Spatial K)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    {s : ℝ} (hs : s ∈ Ioo (1/2:ℝ) 1) (ha : Morrey.SpatialHolder D.T D.a s) :
    ∃ m : ℕ, 2 ≤ m ∧ 1/2+1/(m:ℝ) < s ∧
    ∃ (φ : ℕ → smoothCompactTests), V5.Tests.Core φ ∧
      ∃ F : Sequence D P μ φ, F.U.mode = .plain ∧ F.m = m ∧
        ∃ h : F.Limit, ∃ Q, h.WeakSolution Q ∧
          RootEnergy D P F.q.q h.p m .plain F.K ∧ StripEnergy D P F.q.q h.p .plain ∧
          ∀ c : Convention D, Sequence.Limit.Unique.{u} h Q c ∧
            Sequence.Limit.StronglyRealizable.{u} h Q c := by
  obtain ⟨m,hm,hg,hc⟩ := Morrey.criterion D P μ ha hs
  exact ⟨m,hm,hg,strong_flux.{u} D P hr hx hy hi hm hc⟩

end
end LSV.Calibration.CIR
