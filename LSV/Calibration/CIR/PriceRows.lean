/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorComparison
import LSV.Calibration.CIR.WeakSolution

/-!
# Log price, price and CIR equations driven by the prescribed pair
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


def cash (h : F.Limit) (w : Point) :=
  exp w.2.1 * √(D.a (w.1,w.2.1)) * √w.2.2 * (√(Physical.mean h.p (w.1,w.2.1)))⁻¹

theorem cash_measurable : Measurable h.cash := by
  have ha := D.H.measurable
  have hm := Physical.mean_measurable h.measurable
  unfold cash
  fun_prop

def logRow (h : F.Limit) (c : Convention D) : TwoDriverScalarCoefficients where
  drift := fun z => -Physical.price D h.p z / 2
  diffusion₁ := fun z => √(Physical.price D h.p z) * c.e (z.1,z.2.1)
  diffusion₂ := fun z => √(Physical.price D h.p z) * √(1-c.e (z.1,z.2.1)^2)
  drift_measurable := (Physical.entries_measurable D P h.p h.measurable 0).neg.div_const _
  diffusion₁_measurable := (Physical.entries_measurable D P h.p h.measurable 0).sqrt.mul
    (c.me.comp (measurable_fst.prodMk measurable_snd.fst))
  diffusion₂_measurable := (Physical.entries_measurable D P h.p h.measurable 0).sqrt.mul
    ((measurable_const.sub ((c.me.comp (measurable_fst.prodMk measurable_snd.fst)).pow_const _)).sqrt)

def cashRow (h : F.Limit) (c : Convention D) : TwoDriverScalarCoefficients where
  drift := fun _ => 0
  diffusion₁ := fun z => h.cash z * c.e (z.1,z.2.1)
  diffusion₂ := fun z => h.cash z * √(1-c.e (z.1,z.2.1)^2)
  drift_measurable := measurable_const
  diffusion₁_measurable := h.cash_measurable.mul
    (c.me.comp (measurable_fst.prodMk measurable_snd.fst))
  diffusion₂_measurable := h.cash_measurable.mul
    ((measurable_const.sub ((c.me.comp (measurable_fst.prodMk measurable_snd.fst)).pow_const _)).sqrt)

section
variable {Ω : Type*} [MeasurableSpace Ω]

def DrivenPrice (h : F.Limit) (c : Convention D) (ν : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → Paths D.T) :=
  (pathHorizon D.T).HasTwoDriverCoordinate D.pos.le (h.logRow c) Prod.fst ν ℱ X
    (fun t o => (W o t).1) (fun t o => (W o t).2)

def DrivenCash (h : F.Limit) (c : Convention D) (ν : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → Paths D.T) :=
  (pathHorizon D.T).HasTwoDriverCoordinate D.pos.le (h.cashRow c) (fun z => exp z.1) ν ℱ X
    (fun t o => (W o t).1) (fun t o => (W o t).2)

end

structure Source (h : F.Limit) (L : ProbabilityMeasure (Paths D.T)) (c : Convention D)
    (U : Paths D.T → Paths D.T) : Prop where
  solution : h.WeakSolution L
  pair : V5.BrownianPair (D.data P) (L : Measure _) (natural D L) U
  price : h.DrivenPrice c (L : Measure _) (natural D L) id U
  factor : DrivenFactor c P (L : Measure _) (natural D L) id U
  cash : h.DrivenCash c (L : Measure _) (natural D L) id U

end Limit

end Sequence

end
end LSV.Calibration.CIR
