/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.NormalizedCurve
import LSV.Interval.ClockGenerator
import LSV.Interval.LinearOriginalGeneratorMartingales

/-!
# Superposition for the calibrated V5 equation and return to physical time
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

open LSV.Interval.Clock
variable {L : ProbabilityMeasure (Paths d.T)}

namespace Equation
variable (h : Equation H B μ Q p C)

def field (h : Equation H B μ Q p C) : PlanarCoefficientField where
  drift := ![fun w => -(d.variance p w)/2,d.b]
  covariance := ![d.variance p,d.covariance p,fun w => d.eta w^2]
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
    h.field.generator f w = d.action p f w := by
  rw [PlanarCoefficientField.generator_formula]
  change -(d.variance p w)/2 * dx f w.2 + d.b w * dy f w.2 +
    d.variance p w * dx (dx f) w.2/2 +
    d.covariance p w * dy (dx f) w.2 + d.eta w^2 * dy (dy f) w.2/2 = _
  unfold Data.action
  ring

structure PathLaw (h : Equation H B μ Q p C) (L : ProbabilityMeasure (Paths d.T)) : Prop where
  marginal : ∀ t : Icc (0:ℝ) d.T, (L : Measure (Paths d.T)).map (fun z => z t) =
    (C t.val : Measure (ℝ × ℝ))
  martingale : ∀ f : smoothCompactTests,
    Martingale (h.field.pathGeneratorCompensated f d.T d.T_pos.le)
      (planarNaturalPathFiltration d.T) (L : Measure _)

end Equation
theorem Equation.pull_law (h : Equation H B μ Q p C) (c : Clock)
    (G : PlanarCoefficientField)
    (he : ∀ (f : smoothCompactTests) w, G.generator f w = (h.changed c).generator f w)
    (N : ProbabilityMeasure (Paths (c.change d.T)))
    (hm : ∀ t : Icc (0:ℝ) (c.change d.T),
      planarPathMarginal _ (c.change_pos d.T_pos).le N t.val = (h.changed c).law t.val)
    (hN : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Martingale (G.pathGeneratorCompensated φ _ (c.change_pos d.T_pos).le)
        (planarNaturalPathFiltration (c.change d.T)) (N : Measure _)) :
    h.PathLaw (N.map (c.pull d.T)) := by
  constructor
  · intro t
    have hh := hm (c.forward d.T t)
    rw [planarPathMarginal_of_mem,h.changed_law c (c.forward d.T t).property] at hh
    change N.map (fun z => z (c.forward d.T t)) = C (c.change.symm (c.change t)) at hh
    rw [c.change.symm_apply_apply] at hh
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (ContinuousMap.measurable_eval t)
      (c.pull_continuous d.T).measurable,← hh,ProbabilityMeasure.toMeasure_map]
    rfl
  intro f
  apply c.martingale d.T N (hN f f.property.1 f.property.2)
    (h.field.pathGeneratorCompensated_measurable f f.property.1 _ _)
    (h.field.pathGeneratorCompensated_past f _ _)
  intro t z
  have heq : G.generator f = c.field (h.field.generator f) := by
    funext w
    rw [he,h.changed_generator c f,Clock.field,h.generator_eq]
  have h₀ : c.forward d.T ⟨0,le_rfl,d.T_pos.le⟩ =
      ⟨0,le_rfl,(c.change_pos d.T_pos).le⟩ := Subtype.ext c.change_zero
  unfold PlanarCoefficientField.pathGeneratorCompensated
  rw [heq,c.path_integral d.T_pos]
  change f (z (c.forward d.T t)) - f (z (c.forward d.T ⟨0,le_rfl,d.T_pos.le⟩)) - _ = _
  rw [h₀]


theorem Equation.superposition (h : Equation H B μ Q p C) :
    ∃ L : ProbabilityMeasure (Paths d.T), h.PathLaw L := by
  obtain ⟨c,hc⟩ := h.exists_normalized
  obtain ⟨N,hm,hN⟩ := (h.changed c).exists_global_path_law_original_generator_martingales hc
  exact ⟨_,h.pull_law c ((h.changed c).originalPathField hc)
    (fun f => (h.changed c).originalPathField_generator_eq hc f) N hm hN⟩

end
end LSV.Calibration.V5
