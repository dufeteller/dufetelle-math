/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PastFactor
import LSV.Calibration.V5.MaximalBarrier

/-!
# Non-exit under the assumptions of V5
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {B : Bounds P D} {H : Target d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}


open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (PastEvent compact_lift)
variable {L : ProbabilityMeasure (Paths d.T)}

namespace Equation.PathLaw
variable {h : Equation H B μ Q p C} (W₀ : h.PathLaw L)

include W₀

theorem event_mass (s t : Icc (0:ℝ) d.T) (hst : s ≤ t) (A : Set (Paths d.T)) :
    (∫ _w, P.C ∂(W₀.event s t A).middle) = (L : Measure _).real A * (P.C * (t.val - s.val)) := by
  change (∫ _w, P.C ∂((volume.restrict (Ioc s.val t.val)).prod
    ((L : Measure (Paths d.T)).restrict A)).map (sample d)) = _
  rw [integral_map_of_stronglyMeasurable (sample_measurable d) stronglyMeasurable_const,
    integral_prod _ (integrable_const _),setIntegral_const,setIntegral_const,
    volume_real_Ioc,max_eq_left (sub_nonneg.mpr (show s.val ≤ t.val from hst)),smul_eq_mul,smul_eq_mul]
  ring

theorem controlled [IsFiniteMeasure (d.scalarModel.occupation p)]
    (J : BarrierTest d) (hj : ∀ w ∈ d.domain, J.rate w ≤ P.C) :
    J.Controlled L P := by
  intro s t hst A hA
  let W := W₀.event s t A
  obtain ⟨he,hj'⟩ := J.event_factor p (W₀.event_tests s t A hst hA) h
  have hh (r : Icc (0:ℝ) d.T) :
      (∫ z, J.u (r.val,z.2) ∂((L : Measure (Paths d.T)).restrict A).map (fun z => z r)) =
        ∫ z in A, J.observable r z ∂(L : Measure _) :=
    integral_map_of_stronglyMeasurable (ContinuousMap.measurable_eval r)
      (J.value.measurable.comp (measurable_const.prodMk measurable_snd)).stronglyMeasurable
  have : IsFiniteMeasure W.middle := isFiniteMeasure_of_le _ W.middle_le
  rw [← hh s,← hh t,← W₀.event_mass s t hst A]
  change (∫ z, J.u (t.val,z.2) ∂W.right) - (∫ z, J.u (s.val,z.2) ∂W.left) ≤
    ∫ _w, P.C ∂W.middle
  have he' : (∫ z, J.u (t.val,z.2) ∂W.right) - (∫ z, J.u (s.val,z.2) ∂W.left) =
      ∫ w, J.rate w ∂W.middle := he
  rw [he']
  exact integral_mono_ae (hj'.mono_measure W.middle_le)
    (integrable_const _) (ae_mono W.middle_le ((d.scalarModel.occupation_domain p).mono hj))

theorem nonexit [IsFiniteMeasure (d.scalarModel.occupation p)] (hμ : P.Initial μ) :
    ∀ᵐ z ∂(L : Measure (Paths d.T)), ∀ t, (z t).2 ∈ d.I := by
  apply nonexit_of_controlled hμ _ W₀.lives W₀.controlled
  rw [W₀.marginal]
  change (C 0 : Measure (ℝ × ℝ)) = _
  rw [h.start]

end Equation.PathLaw
end
end LSV.Calibration.V5
