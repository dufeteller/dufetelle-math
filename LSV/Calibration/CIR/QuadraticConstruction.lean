/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ConfinementChoice
import LSV.Calibration.CIR.InitialInequality
import LSV.Calibration.CIR.QuadraticSequence

/-!
# Construction for every smooth target with the same two constants in (10.1)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Quadratic
variable (P : Parameters) {μ : ProbabilityMeasure (ℝ × ℝ)}


open LSV.Interval.Clock (Paths)
open V5.Parabolic (Field)
variable (D : Market) {m : ℕ} {K : ℝ≥0}

structure Construction (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (m : ℕ)
    (reg : Regime := .quadratic) where
  φ : ℕ → smoothCompactTests
  core : V5.Tests.Core φ
  F : Sequence D P μ φ
  plain : F.U.mode = .plain
  confinement : F.U.U = reg.potential.U
  power : F.m = m
  β : Field
  score : Score.TimeScore D.T F.Z.Q β
  h : F.Limit
  L : ProbabilityMeasure (Paths D.T)
  solution : h.WeakSolution L
  energy : h.Gradients

namespace Construction
variable {D P} {reg : Regime} (U : Construction D P μ m reg)

def N := U.energy.N

def signed := ∫ z, U.β z*log (Physical.mean U.h.p z) ∂U.F.paid

theorem one_le : 1 ≤ U.N := U.energy.one_le

theorem integrable :
    Integrable (fun z => U.β z*log (Physical.mean U.h.p z)) U.F.paid :=
  (U.F.paid_score U.score).integrable_mul (U.h.signed_extraction U.plain U.score).1

end Construction

theorem uniform (hr : D.Spatial K) (hm : 2 ≤ m)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) :
    ∃ B > (0:ℝ), ∃ J > (0:ℝ), ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      Fisher.SpatialSecond D.T a →
      ∃ U : Construction (D.withTarget A) P μ m, U.N ≤ B + J*U.signed := by
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min P.positive (by norm_num : (0:ℝ) < 1/2))
  let C := max (∫ z, potential.U z.2 ∂(μ : Measure (ℝ × ℝ))) (driftBound P)
  obtain ⟨B,hB,J,hJ,hu⟩ := D.initial_inequality P hr hm hi C α
  obtain ⟨φ,hφ⟩ := V5.Tests.exists_core
  refine ⟨B,hB,J,hJ,?_⟩
  intro a A ha hs
  obtain ⟨F,β,hw,he,hb,hp,hαF,hβ⟩ := sequence P (D.withTarget A) φ
    (D.withTarget_spatial hr) hm hy hi hα hα' hs
  obtain ⟨h⟩ := F.limit_exists hφ
  obtain ⟨L,hL⟩ := h.weak_solution hφ hx
  obtain ⟨E,hE⟩ := hu A ha hφ F hw hp hαF (by rw [he];exact le_max_left ..)
    (fun y _ => by rw [hb];exact (drift_bound P y).trans (le_max_right ..)) hβ h hL
  exact ⟨⟨φ,hφ,F,hw,he,hp,β,hβ,h,L,hL,E⟩,hE⟩

end Quadratic
end
end LSV.Calibration.CIR
