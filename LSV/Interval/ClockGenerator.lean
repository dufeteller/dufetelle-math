/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PathField
import LSV.PlanarBorelGeneratorMartingale

/-!
# Returning a solution of the martingale problem to physical time

The martingale identities and the identities of time marginals are
transported by the very same map of continuous paths.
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

theorem InteriorEquation.pull_law (h : InteriorEquation P μ Q p C) (c : Clock)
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

end
end LSV.Interval
