/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CurveStrong
import LSV.Calibration.CIR.CurveCriterion
import LSV.StrongExistence.PriceMarginalRepresentative

/-!
# Calibration at a common conditional mean, Section 10 of the CIR extension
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


/-- Only the conditional first moments are compared. The two joint densities,
the two curves and the path laws may differ. -/
def SameMean (h g : F.Curve) : Prop :=
  mean h.p =ᵐ[(D.model P).base.withDensity (fun z => ENNReal.ofReal (F.q.q z))] mean g.p

theorem SameMean.base (e : h.SameMean g) : mean h.p =ᵐ[(D.model P).base] mean g.p := by
  have ha : (D.model P).base ≪ (D.model P).base.withDensity (fun z => ENNReal.ofReal (F.q.q z)) :=
    withDensity_absolutelyContinuous' F.q.measurable.ennreal_ofReal.aemeasurable
      ((Sequence.Limit.dates D P).mono fun z hz => (ENNReal.ofReal_pos.mpr
        (F.q.positive _ hz z.2)).ne')
  exact ha.ae_le e

theorem SameMean.cash (e : h.SameMean g) :
    g.cash =ᵐ[(D.model P).occupation g.p] h.cash := by
  apply (ae_map_iff measurable_point.aemeasurable
    (measurableSet_eq_fun g.cash_measurable h.cash_measurable)).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae e.base] with z hz
  simp only [Curve.cash,point,hz]

theorem Realizes.samples (r : g.Realizes Q c ν ℱ ξ W X) :
    MeasurePreserving (fun w : Ω × ℝ => (w.2,observe D w.2 (X w.1)))
      (ν.prod (D.model P).clock) ((D.model P).occupation g.p) := by
  have hp : MeasurePreserving (fun w : ℝ × Ω => (w.1,observe D w.1 (X w.2)))
      ((D.model P).clock.prod ν) ((D.model P).occupation g.p) :=
    ⟨(V5.Equation.PathLaw.sample_measurable (D.data P)).comp
      (measurable_fst.prodMk (r.borel.comp measurable_snd)),r.occupation⟩
  exact hp.comp Measure.measurePreserving_swap

theorem Realizes.cash_eq (r : g.Realizes Q c ν ℱ ξ W X) (e : h.SameMean g) :
    ∀ᵐ o ∂ν, ∀ᵐ t ∂volume.restrict (Ioc 0 D.T),
      g.cash (t,observe D t (X o)) = h.cash (t,observe D t (X o)) := by
  have hh := Measure.ae_ae_of_ae_prod (r.samples.quasiMeasurePreserving.ae e.cash)
  exact hh.mono fun _ hw => ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hw

end Curve
end Reference
end
end LSV.Calibration.CIR
