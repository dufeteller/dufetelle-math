/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PathPrice
import LSV.Calibration.CIR.PathSDE
import LSV.Calibration.CIR.Conditioning

/-!
# A calibrated weak solution on the closed half-line, properties (a) through (d)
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

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Limit
variable {F} (h : F.Limit)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)


def observe (D : Market) (s : ℝ) (z : Paths D.T) := z (scalarTimeClamp D.T D.pos.le s)

def Calibrated (h : F.Limit) (L : ProbabilityMeasure (Paths D.T)) : Prop :=
  Measurable (Physical.mean h.p) ∧ (∀ tx, 0 < Physical.mean h.p tx) ∧
  ∀ᵐ t ∂(D.model P).clock,
    Integrable (fun z => (observe D t z).2) (L : Measure (Paths D.T)) ∧
    Integrable (fun z => Physical.mean h.p (t,(observe D t z).1)) (L : Measure (Paths D.T)) ∧
    (fun z => Physical.mean h.p (t,(observe D t z).1)) =ᵐ[(L : Measure (Paths D.T))]
      (L : Measure (Paths D.T))[fun z => (observe D t z).2 |
        MeasurableSpace.comap (fun z => (observe D t z).1) inferInstance]

theorem PathLaw.calibrated {h : F.Limit} (W₀ : h.PathLaw L) : h.Calibrated L := by
  refine h.process_moment (L : Measure (Paths D.T)) (observe D)
    (fun _ => ContinuousMap.measurable_eval _) ?_
  filter_upwards [h.slices,(D.model P).ae_clock] with t hs ht
  let s : Icc (0:ℝ) D.T := ⟨t,Ioc_subset_Icc_self ht⟩
  have he : scalarTimeClamp D.T D.pos.le t = s :=
    Subtype.ext (scalarTimeClamp_value _ _ _ s.2)
  unfold observe
  rw [he,W₀.marginal]
  exact hs

structure WeakSolution (h : F.Limit) (L : ProbabilityMeasure (Paths D.T)) : Prop where
  law : h.PathLaw L
  sde : Nonempty (h.WeakSDE L)
  initial : (L : Measure (Paths D.T)).map (fun z => z (origin D)) = (μ : Measure (ℝ × ℝ))
  nonnegative : ∀ᵐ z ∂(L : Measure (Paths D.T)), ∀ t, 0 ≤ (z t).2
  positive_ae : ∀ᵐ z ∂(L : Measure (Paths D.T)), ∀ᵐ s ∂(D.model P).clock, 0 < (observe D s z).2
  calibrated : h.Calibrated L
  projected : ∀ t : Icc (0:ℝ) D.T, (L : Measure (Paths D.T)).map (fun z => (z t).1) =
    ((D.target P).prices μ t : Measure ℝ)
  true_price : Martingale (fun t (z : Paths D.T) => exp (z t).1) (natural D L) (L : Measure _)
  occupation : ((D.model P).clock.prod (L : Measure (Paths D.T))).map
    (fun w => (w.1,observe D w.1 w.2)) = (D.model P).occupation h.p

theorem weak_solution (hφ : V5.Tests.Core φ)
    (hμ : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ))) :
    ∃ L, h.WeakSolution L := by
  obtain ⟨L,hL⟩ := h.superposition hφ
  refine ⟨L,hL,hL.sde,?_,hL.nonnegative,hL.positive_ae,hL.calibrated,?_,hL.true_price hμ,
    hL.occupation⟩
  · rw [hL.marginal]
    exact congrArg (fun m : ProbabilityMeasure (ℝ × ℝ) => (m : Measure (ℝ × ℝ))) h.start
  intro t
  rw [(D.target P).prices_eq F.Z F.equation t.2]
  exact hL.projected t

end Limit

end Sequence

end
end LSV.Calibration.CIR
