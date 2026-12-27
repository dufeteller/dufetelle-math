/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PlainCuts

/-!
# Theorem 2(i) and the strong implication of (1.4)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}

variable {c : Convention D} {K : ℝ≥0} {W : ℝ × ℝ → ℝ} {B : ℝ}


open LSV.Interval.Clock
variable {Q : ProbabilityMeasure (Paths D.T)}

theorem WeakSolution.of_small_cuts.{u} (hs : L.WeakSolution Q) (hr : D.Spatial K)
    (hc : ∀ S : Strip D, L.SmallCuts S) (c : Convention D) :
    Unique.{u} L Q c ∧ StronglyRealizable.{u} L Q c :=
  ⟨approximation_unique hs fun S => (hc S).approximation hr c,
    approximation_strong hs fun S => (hc S).approximation hr c⟩

theorem WeakSolution.strong_plain.{u} (hs : L.WeakSolution Q) (hr : D.Spatial K)
    (he : StripEnergy D P F.q.q L.p .plain) (c : Convention D) :
    Unique.{u} L Q c ∧ StronglyRealizable.{u} L Q c :=
  hs.of_small_cuts hr (L.plain_cuts he) c

end Limit
end Sequence

/-- The selected joint law works for every admissible convention.
The initial factor may vanish with positive probability. -/
theorem strong_time_score.{u} (D : Market) (P : Parameters) {K : ℝ≥0} (hr : D.Spatial K)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    {β : ℝ × ℝ → ℝ} (hβ : Score.TimeScore D.T ((D.target P).prices μ) β)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ (φ : ℕ → smoothCompactTests), V5.Tests.Core φ ∧
      ∃ F : Sequence D P μ φ, F.U.mode = .plain ∧ F.m = m ∧
        ∃ h : F.Limit, ∃ Q, h.WeakSolution Q ∧
          RootEnergy D P F.q.q h.p m .plain F.K ∧ StripEnergy D P F.q.q h.p .plain ∧
          ∀ c : Convention D, Sequence.Limit.Unique.{u} h Q c ∧
            Sequence.Limit.StronglyRealizable.{u} h Q c := by
  obtain ⟨φ,hφ,F,hw,hm',h,Q,hq,he,hs⟩ := weak_time_score D P hr hx hy hi hβ hm
  exact ⟨φ,hφ,F,hw,hm',h,Q,hq,he,hs,hq.strong_plain hr hs⟩

end
end LSV.Calibration.CIR
