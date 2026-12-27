/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.TorusMomentFunctional
import Foundations.Probability.RieszProbabilityCurve

open MeasureTheory Set Filter
open scoped Topology CompactlySupported
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- The Riesz measure of the selected torus moment functional is a probability
measure at each time in the closed interval. Normalization follows from its value on the constant one. -/
theorem torusMoment_riesz_probability (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    IsProbabilityMeasure (RealRMK.rieszMeasure (S.torusMomentFunctional hg L t ht)) :=
  rieszMeasure_isProbability_of_one _ (S.torusMomentFunctional_one hg L t ht)

/-- A genuine probability measure representing ALL constructed moments at
once. Its existence follows from kernel-checked Riesz representation. -/
def torusLaw (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : Icc (0:ℝ) g.T) : ProbabilityMeasure (UnitAddTorus (Fin 2)) :=
  ⟨RealRMK.rieszMeasure (S.torusMomentFunctional hg L t t.property),
    S.torusMoment_riesz_probability hg L t t.property⟩

theorem torusLaw_integral (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : Icc (0:ℝ) g.T) (f : C(UnitAddTorus (Fin 2),ℝ)) :
    (∫ z, f z ∂(S.torusLaw hg L t : Measure (UnitAddTorus (Fin 2))))=S.torusMoment hg L f t := by
  exact RealRMK.integral_rieszMeasure (S.torusMomentFunctional hg L t t.property)
    (CompactlySupportedContinuousMap.continuousMapEquiv f)

/-- Narrow continuity is PROVED from constructed continuous moments, not
postulated in the probability data. -/
theorem torusLaw_continuous (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Continuous (S.torusLaw hg L) := by
  exact continuous_riesz_probability_curve
    (fun t : Icc (0 : ℝ) g.T => S.torusMomentFunctional hg L t t.property)
    (fun t => S.torusMomentFunctional_one hg L t t.property)
    (fun f => continuousOn_iff_continuous_domRestrict.mp
      (S.torusMoment_continuous hg L f.toContinuousMap))

theorem torusLaw_initial_moments (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (f : C(UnitAddTorus (Fin 2),ℝ)) :
    (∫ z, f z ∂(S.torusLaw hg L ⟨0,le_rfl,g.positive_T.le⟩ : Measure (UnitAddTorus (Fin 2))))=
      densityTestPairing g.initial.Lx g.initial.Ly g.initial.p
        (fun z => f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) := by
  rw [S.torusLaw_integral]
  exact (S.continuousMoment_spec hg L _
    (f.continuous.comp (normalizedTorusPoint_continuous _ _))
    (normalized_torus_test_periodic _ _ g.initial.hLx g.initial.hLy f)).2.2.2
end SelectedFiniteDensitySequence
end
end LSV
