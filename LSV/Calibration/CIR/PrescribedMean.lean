/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FixedLaw

/-!
# CIR extension, Lemma 6 and Proposition 4 at a prescribed conditional mean
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}

namespace Reference
variable (F : Reference D P μ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Curve
variable {F} (h : F.Curve)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

open OriginalLSVCoefficientValues
open LSV.Interval (integral_version martingale_completed)

variable {h} {c : Convention D} {U : Paths D.T → Paths D.T}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths D.T}


open LSV.Interval (point measurable_point)
open Physical
variable {g k : F.Curve} {Q : ProbabilityMeasure (Paths D.T)} {ξ : Ω → ℝ × ℝ}


/-- Three conclusions with a single initial law and driver convention.
In the comparison, neither competitor is assumed to have the reference path law. -/
structure FixedUniqueness.{u} (h : F.Curve) (L : ProbabilityMeasure (Paths D.T))
    (c : Convention D) : Prop where
  strong : StronglyRealizable.{u} h L c
  law : Determines.{u} h L c
  compare : ∀ {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
      {ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω)}
      {ξ : Ω → ℝ × ℝ} {W X Y : Ω → Paths D.T} {g k : F.Curve}
      {Q R : ProbabilityMeasure (Paths D.T)},
      relativeCompletedFiltration ν ℱ = ℱ → V5.BrownianPair (D.data P) ν ℱ W →
      g.Realizes Q c ν ℱ ξ W X → k.Realizes R c ν ℱ ξ W Y →
      h.SameMean g → h.SameMean k → X =ᵐ[ν] Y

theorem fixed_approximation.{u} (hs : h.WeakSolution L)
    (hb : ∀ S : Strip D, h.Approximation c S) : FixedUniqueness.{u} h L c := by
  have hh := shared_budget fun S => (hb S).strip_charge
  refine ⟨approximation_strong hs hb,determines hs hh (approximation_unique hs hb),?_⟩
  intro Ω _ ν _ ℱ ξ W X Y g k Q R hc hw hx hy ex ey
  exact hh.compare hc hw hx hy ex ey

/-- Lemma 6 with the exact error product from (78). -/
theorem lemma_six.{u} (hs : h.WeakSolution L)
    (hb : ∀ S : Strip D, h.Criterion c S) : FixedUniqueness.{u} h L c :=
  fixed_approximation hs fun S => (hb S).approximation

/-- Proposition 4. Only the reference density has to satisfy (6). -/
theorem proposition_four.{u} {K : ℝ≥0} (hs : h.WeakSolution L) (hr : D.Spatial K)
    (he : StripEnergy D P F.q.q h.p .plain) (c : Convention D) :
    FixedUniqueness.{u} h L c :=
  fixed_approximation hs fun S => (h.plain_cuts he S).approximation hr c

end Curve
end Reference
end
end LSV.Calibration.CIR
