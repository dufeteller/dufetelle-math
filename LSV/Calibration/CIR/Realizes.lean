/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Decoder

/-!
# Exact calibration and occupation under transfer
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

open OriginalLSVCoefficientValues
open LSV.Interval (integral_version martingale_completed)

variable {h} {c : Convention D} {U : Paths D.T → Paths D.T}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths D.T}


def Exact (h : F.Limit) (ν : Measure Ω) (X : Ω → Paths D.T) : Prop :=
  ∀ᵐ t ∂(D.model P).clock,
    let Z := fun o => observe D t (X o)
    Integrable (fun o => (Z o).2) ν ∧
    Integrable (fun o => Physical.mean h.p (t,(Z o).1)) ν ∧
    (fun o => Physical.mean h.p (t,(Z o).1)) =ᵐ[ν]
      ν[fun o => (Z o).2 | MeasurableSpace.comap (fun o => (Z o).1) inferInstance]

theorem WeakSolution.exact (s : h.WeakSolution L)
    (hx : Measurable X) (hl : HasLaw X (L : Measure (Paths D.T)) ν) :
    h.Exact ν X := by
  let Z := fun t o => observe D t (X o)
  have hm (t : ℝ) : Measurable (Z t) := (ContinuousMap.measurable_eval _).comp hx
  suffices hh : ∀ᵐ t ∂(D.model P).clock, ν.map (Z t) = (D.model P).sliceLaw h.p t from
    (h.process_moment ν Z hm hh).2.2
  filter_upwards [h.slices,(D.model P).ae_clock] with t hs ht
  let r : Icc (0:ℝ) D.T := ⟨t,Ioc_subset_Icc_self ht⟩
  have he : scalarTimeClamp D.T D.pos.le t = r :=
    Subtype.ext (scalarTimeClamp_value _ _ _ r.2)
  change ν.map (observe D t ∘ X) = _
  rw [← Measure.map_map (show Measurable (observe D t) from
    ContinuousMap.measurable_eval _) hx,hl.map_eq]
  unfold observe
  rw [he,s.law.marginal]
  exact hs

theorem WeakSolution.path_map (s : h.WeakSolution L)
    (hx : Measurable X) (hl : HasLaw X (L : Measure (Paths D.T)) ν) :
    MeasurePreserving (fun w : ℝ × Ω => (w.1,observe D w.1 (X w.2)))
      ((D.model P).clock.prod ν) ((D.model P).occupation h.p) := by
  have hp : MeasurePreserving X ν (L : Measure (Paths D.T)) := ⟨hx,hl.map_eq⟩
  have hh : MeasurePreserving (V5.Equation.PathLaw.sample (D.data P))
      ((D.model P).clock.prod (L : Measure (Paths D.T))) ((D.model P).occupation h.p) :=
    ⟨V5.Equation.PathLaw.sample_measurable (D.data P),s.occupation⟩
  exact hh.comp ((MeasurePreserving.id (D.model P).clock).prod hp)

structure Realizes (h : F.Limit) (L : ProbabilityMeasure (Paths D.T)) (c : Convention D)
    (ν : Measure Ω) (ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → ℝ × ℝ) (W X : Ω → Paths D.T) : Prop where
  borel : Measurable X
  adapted : StronglyAdapted ℱ (fun t o => X o t)
  initial : ∀ᵐ o ∂ν, X o (origin D) = ξ o
  law : HasLaw X (L : Measure (Paths D.T)) ν
  nonnegative : ∀ᵐ o ∂ν, ∀ t, 0 ≤ (X o t).2
  positive_ae : ∀ᵐ o ∂ν, ∀ᵐ s ∂(D.model P).clock, 0 < (observe D s (X o)).2
  log_price : h.DrivenPrice c ν ℱ X W
  factor : DrivenFactor c P ν ℱ X W
  cash : h.DrivenCash c ν ℱ X W
  exact : h.Exact ν X
  calibration : ∀ t : Icc (0:ℝ) D.T, ν.map (fun o => (X o t).1) =
    ((D.target P).prices μ t : Measure ℝ)
  price : Martingale (fun t o => exp (X o t).1) ℱ ν
  occupation : ((D.model P).clock.prod ν).map (fun w => (w.1,observe D w.1 (X w.2))) =
    (D.model P).occupation h.p

end Limit

end Sequence

end
end LSV.Calibration.CIR
