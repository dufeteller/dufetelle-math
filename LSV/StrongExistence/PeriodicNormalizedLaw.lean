/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicPathLift
import LSV.TorusFactorMarginal
import Mathlib.Probability.IdentDistrib

/-! Identification of the physical torus laws of the stochastic solutions
from the normalized laws of the periodic forward equation. -/

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace LSV

/-- Rescale the coordinates of the unit torus to their physical periods. -/
def physicalTorusPoint (Lx Ly : ℝ) (hx : Lx ≠ 0) (hy : Ly ≠ 0)
    (z : UnitAddTorus (Fin 2)) : AddCircle Lx × AddCircle Ly :=
  (AddCircle.homeomorphAddCircle (1 : ℝ) Lx one_ne_zero hx (z 0),
    AddCircle.homeomorphAddCircle (1 : ℝ) Ly one_ne_zero hy (z 1))

theorem physicalTorusPoint_continuous (Lx Ly : ℝ) (hx : Lx ≠ 0) (hy : Ly ≠ 0) :
    Continuous (physicalTorusPoint Lx Ly hx hy) :=
  ((AddCircle.homeomorphAddCircle (1 : ℝ) Lx one_ne_zero hx).continuous.comp (continuous_apply 0)).prodMk
    ((AddCircle.homeomorphAddCircle (1 : ℝ) Ly one_ne_zero hy).continuous.comp (continuous_apply 1))

theorem physicalTorusPoint_normalized (Lx Ly : ℝ) (hx : Lx ≠ 0) (hy : Ly ≠ 0) (z : ℝ × ℝ) :
    physicalTorusPoint Lx Ly hx hy (normalizedTorusPoint Lx Ly z) =
      ((z.1 : AddCircle Lx),(z.2 : AddCircle Ly)) := by
  apply Prod.ext
  · simp [physicalTorusPoint,normalizedTorusPoint,AddCircle.homeomorphAddCircle_apply_mk,
      div_mul_cancel₀ _ hx]
  · simp [physicalTorusPoint,normalizedTorusPoint,AddCircle.homeomorphAddCircle_apply_mk,
      div_mul_cancel₀ _ hy]

/-- Equality of the normalized one-time law curves of the forward
solutions implies equality of the actual physical torus one-time laws. -/
theorem periodic_time_laws_of_normalized_law_equality
    {T Lx Ly : ℝ} (hx : Lx ≠ 0) (hy : Ly ≠ 0)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω')
    (X : Ω → C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly))
    (Y : Ω' → C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly))
    (hX : Measurable X) (hY : Measurable Y)
    (Q R : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2)))
    (hQ : ∀ t : Icc (0 : ℝ) T, ((Q t.val : Measure _).map (physicalTorusPoint Lx Ly hx hy)) =
      μ.map (fun w => X w t))
    (hR : ∀ t : Icc (0 : ℝ) T, ((R t.val : Measure _).map (physicalTorusPoint Lx Ly hx hy)) =
      ν.map (fun w => Y w t))
    (he : EqOn Q R (Icc 0 T)) :
    ∀ t : Icc (0 : ℝ) T, IdentDistrib (fun w => X w t) (fun w => Y w t) μ ν := by
  intro t
  refine ⟨((ContinuousMap.measurable_eval t).comp hX).aemeasurable,
    ((ContinuousMap.measurable_eval t).comp hY).aemeasurable,?_⟩
  rw [← hQ t,← hR t,he t.2]

end LSV
