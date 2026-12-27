/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ClockEquation
import LSV.Interval.ClockCompensation
import LSV.PlanarPathGeneratorProcess

/-!
# The physical drift and covariance on path space

Use the variance and the mixed term already identified in the
calibrated equation. Compact tests see exactly the same operator.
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

namespace InteriorEquation
variable (h : InteriorEquation P μ Q p C)

def field (h : InteriorEquation P μ Q p C) : PlanarCoefficientField where
  drift := ![fun w => -(d.variance p w)/2,d.b]
  covariance := ![d.variance p,d.cross p,fun w => d.eta w^2]
  drift_measurable := by
    intro i
    fin_cases i
    · exact (d.entries_measurable p h.measurable 0).neg.div_const 2
    · exact d.mb
  covariance_measurable := by
    intro i
    fin_cases i
    · exact d.entries_measurable p h.measurable 0
    · exact d.entries_measurable p h.measurable 1
    · exact d.entries_measurable p h.measurable 2

theorem generator_eq (f : smoothCompactTests) (w : Point) :
    h.field.generator f w = d.planar p f w := by
  rw [PlanarCoefficientField.generator_formula]
  change -(d.variance p w)/2 * testDx f w.2 + d.b w * testDy f w.2 +
    d.variance p w * testDx (testDx f) w.2/2 +
    d.cross p w * testDy (testDx f) w.2 + d.eta w^2 * testDy (testDy f) w.2/2 = _
  unfold Model.planar
  ring

theorem interior_generator (f : InteriorTest d) :
    h.field.generator f.φ = f.action p := by
  funext w
  rw [h.generator_eq]
  unfold Model.planar InteriorTest.action
  rw [neg_mul,← sub_eq_add_neg]
  rfl

structure PathLaw (h : InteriorEquation P μ Q p C) (L : ProbabilityMeasure (Paths d.T)) : Prop where
  marginal : ∀ t : Icc (0:ℝ) d.T, (L : Measure (Paths d.T)).map (fun z => z t) =
    (C t.val : Measure (ℝ × ℝ))
  martingale : ∀ f : smoothCompactTests,
    Martingale (h.field.pathGeneratorCompensated f d.T d.T_pos.le)
      (planarNaturalPathFiltration d.T) (L : Measure _)

end InteriorEquation
end
end LSV.Interval
