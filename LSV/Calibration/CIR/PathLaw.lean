/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.NormalizedCurve
import LSV.Interval.ClockGenerator
import LSV.Interval.LinearOriginalGeneratorMartingales

/-!
# Superposition for the CIR law and martingale problem in physical time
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

open LSV.Interval.Clock

def field (h : F.Limit) : PlanarCoefficientField where
  drift := ![fun w => -(Physical.price D h.p w)/2,(D.data P).b]
  covariance := ![Physical.price D h.p,Physical.covariance D P h.p,fun w => (D.data P).eta w^2]
  drift_measurable := by
    intro i
    fin_cases i
    · exact (Physical.entries_measurable D P h.p h.measurable 0).neg.div_const 2
    · exact (D.data P).mb
  covariance_measurable := by
    intro i
    fin_cases i
    · exact Physical.entries_measurable D P h.p h.measurable 0
    · exact Physical.entries_measurable D P h.p h.measurable 1
    · exact Physical.entries_measurable D P h.p h.measurable 2

theorem generator_eq (f : smoothCompactTests) (w : Point) :
    h.field.generator f w = Physical.action D P h.p f w := by
  rw [PlanarCoefficientField.generator_formula]
  change -(Physical.price D h.p w)/2 * dx f w.2 + (D.data P).b w * dy f w.2 +
    Physical.price D h.p w * dx (dx f) w.2/2 +
    Physical.covariance D P h.p w * dy (dx f) w.2 + (D.data P).eta w^2 * dy (dy f) w.2/2 = _
  unfold Physical.action
  ring

structure PathLaw (h : F.Limit) (L : ProbabilityMeasure (Paths D.T)) : Prop where
  marginal : ∀ t : Icc (0:ℝ) D.T, (L : Measure (Paths D.T)).map (fun z => z t) =
    (h.ν t.val : Measure (ℝ × ℝ))
  martingale : ∀ f : smoothCompactTests,
    Martingale (h.field.pathGeneratorCompensated f D.T D.pos.le)
      (planarNaturalPathFiltration D.T) (L : Measure _)

theorem pull_law (h : F.Limit) (c : Clock)
    (G : PlanarCoefficientField)
    (he : ∀ (f : smoothCompactTests) w, G.generator f w = (h.changed c).generator f w)
    (N : ProbabilityMeasure (Paths (c.change D.T)))
    (hm : ∀ t : Icc (0:ℝ) (c.change D.T),
      planarPathMarginal _ (c.change_pos D.pos).le N t.val = (h.changed c).law t.val)
    (hN : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      Martingale (G.pathGeneratorCompensated g _ (c.change_pos D.pos).le)
        (planarNaturalPathFiltration (c.change D.T)) (N : Measure _)) :
    h.PathLaw (N.map (c.pull D.T)) := by
  constructor
  · intro t
    have hh := hm (c.forward D.T t)
    rw [planarPathMarginal_of_mem,h.changed_law c (c.forward D.T t).property] at hh
    change N.map (fun z => z (c.forward D.T t)) = h.ν (c.change.symm (c.change t)) at hh
    rw [c.change.symm_apply_apply] at hh
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (ContinuousMap.measurable_eval t)
      (c.pull_continuous D.T).measurable,← hh,ProbabilityMeasure.toMeasure_map]
    rfl
  intro f
  apply c.martingale D.T N (hN f f.property.1 f.property.2)
    (h.field.pathGeneratorCompensated_measurable f f.property.1 _ _)
    (h.field.pathGeneratorCompensated_past f _ _)
  intro t z
  have heq : G.generator f = c.field (h.field.generator f) := by
    funext w
    rw [he,h.changed_generator c f,Clock.field,h.generator_eq]
  have h₀ : c.forward D.T ⟨0,le_rfl,D.pos.le⟩ =
      ⟨0,le_rfl,(c.change_pos D.pos).le⟩ := Subtype.ext c.change_zero
  unfold PlanarCoefficientField.pathGeneratorCompensated
  rw [heq,c.path_integral D.pos]
  change f (z (c.forward D.T t)) - f (z (c.forward D.T ⟨0,le_rfl,D.pos.le⟩)) - _ = _
  rw [h₀]


theorem superposition (h : F.Limit) (hφ : V5.Tests.Core φ) :
    ∃ L : ProbabilityMeasure (Paths D.T), h.PathLaw L := by
  obtain ⟨c,hc⟩ := h.exists_normalized hφ
  obtain ⟨N,hm,hN⟩ := (h.changed c).exists_global_path_law_original_generator_martingales hc
  exact ⟨_,h.pull_law c ((h.changed c).originalPathField hc)
    (fun f => (h.changed c).originalPathField_generator_eq hc f) N hm hN⟩

end Limit

end Sequence

end
end LSV.Calibration.CIR
