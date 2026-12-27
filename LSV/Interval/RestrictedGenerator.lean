/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PathOccupation
import LSV.Interval.Envelope

/-!
# Generator identity on each event in the past

Integrate the martingale identity on the event. Fubini gives an
absolutely continuous scalar function of the upper endpoint, so that
the ordinary product rule is available for time-dependent tests.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}


open Clock
variable {L : ProbabilityMeasure (Paths d.T)}

namespace InteriorEquation.PathLaw
variable {h : InteriorEquation P μ Q p C} (H : h.PathLaw L)

variable (A : Set (Paths d.T)) (f : InteriorTest d)

def expectation (A : Set (Paths d.T)) (L : ProbabilityMeasure (Paths d.T))
    (g : Point → ℝ) (r : ℝ) :=
  ∫ z in A, g (sample d (r,z)) ∂(L : Measure (Paths d.T))

def testValue (f : InteriorTest d) (w : Point) := f.φ w.2

theorem expectation_at (t : Icc (0:ℝ) d.T) :
    expectation A L (testValue f) t.val =
      ∫ z in A, f.φ (z t) ∂(L : Measure (Paths d.T)) := by
  simp only [expectation,sample_at,testValue]

include H

theorem rate_integrable :
    Integrable (f.action p ∘ sample d)
      (d.clock.prod ((L : Measure (Paths d.T)).restrict A)) :=
  (H.pull_integrable (f.action_measurable h.measurable) (h.equation f).1).mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)

theorem primitive (t : Icc (0:ℝ) d.T) :
    Integrable (planarPathCoefficientIntegral (f.action p) d.T d.T_pos.le t.val)
        ((L : Measure (Paths d.T)).restrict A) ∧
      (∫ z in A, planarPathCoefficientIntegral (f.action p) d.T d.T_pos.le t.val z
        ∂(L : Measure (Paths d.T))) =
      ∫ r in Ioc 0 t.val, expectation A L (f.action p) r := by
  have ht : volume.restrict (Ioc 0 t.val) ≤ d.clock :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)) le_rfl
  have hi := (H.rate_integrable A f).mono_measure (Measure.prod_mono ht le_rfl)
  exact ⟨hi.integral_prod_right,(integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

theorem restricted_increment (s t : Icc (0:ℝ) d.T) (hst : s ≤ t)
    (hA : MeasurableSet[planarNaturalPathFiltration d.T s] A) :
    expectation A L (testValue f) t.val - expectation A L (testValue f) s.val =
      ∫ r in Ioc s.val t.val, expectation A L (f.action p) r := by
  have hm := (H.martingale f.φ).setIntegral_eq hst hA
  have hi (r : Icc (0:ℝ) d.T) :
      Integrable (fun z => f.φ (z r)) ((L : Measure (Paths d.T)).restrict A) :=
    compact_lift f.φ (ContinuousMap.measurable_eval r)
  let o : Icc (0:ℝ) d.T := ⟨0,le_rfl,d.T_pos.le⟩
  have hi' (r : Icc (0:ℝ) d.T) :
      Integrable (fun z => f.φ (z r) - f.φ (z o)) ((L : Measure (Paths d.T)).restrict A) :=
    (hi r).sub (hi o)
  unfold PlanarCoefficientField.pathGeneratorCompensated at hm
  rw [h.interior_generator f,
    integral_sub (hi' s) (H.primitive A f s).1,
    integral_sub (hi' t) (H.primitive A f t).1,
    integral_sub (hi s) (hi o),integral_sub (hi t) (hi o),
    (H.primitive A f s).2,(H.primitive A f t).2] at hm
  have hr : IntegrableOn (expectation A L (f.action p)) (Icc 0 d.T) :=
    (H.rate_integrable A f).integral_prod_left
  rw [← primitive_increment hr s.2 t.2 hst,expectation_at,expectation_at]
  linarith

end InteriorEquation.PathLaw
end
end LSV.Interval
