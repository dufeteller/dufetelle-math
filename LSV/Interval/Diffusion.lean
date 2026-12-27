/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PlanarStoppedCovarianceMartingale
import LSV.PlanarPathOccupationL1
import LSV.StoppedProgressiveL1
import LSV.Interval.PathHorizon

/-!
# An integrable planar martingale problem

All integrability conditions concern the occupation of the given
path law. Only the time horizon of the stochastic integral library
is used. Neither coefficient regularity nor moments at the initial
time enter the coordinate localization.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : OriginalLSVCoefficientValues}

def timeOccupation (hT : 0 < d.T) (ν : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) :=
  (compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le ν)
    (planarPathMarginal_continuous d.T hT.le ν)

structure Diffusion (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (c : PlanarCoefficientField) (ν : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) : Prop where
  compact : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Martingale (c.pathGeneratorCompensated φ d.T hT.le)
      (planarNaturalPathFiltration d.T) (ν : Measure _)
  generator : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (c.generator φ) (timeOccupation (d := d) hT ν)
  drift : ∀ i, Integrable (c.drift i) (timeOccupation (d := d) hT ν)
  covariance : ∀ k, Integrable (c.covariance k) (timeOccupation (d := d) hT ν)
  positive : ∀ i : Fin 2, ∀ t ∈ Icc 0 d.T, ∀ z,
    0 < c.covariance (PlanarCoefficientField.coordinateCovarianceIndex i i) (t,z)

namespace Diffusion
variable {hT : 0 < d.T} {c : PlanarCoefficientField}
  {ν : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)} (H : Diffusion d hT c ν)

theorem sample_integrable {g : ℝ × ℝ × ℝ → ℝ} (hm : Measurable g)
    (hi : Integrable g (timeOccupation (d := d) hT ν)) :
    Integrable (fun w : ℝ × C(Icc (0:ℝ) d.T,ℝ×ℝ) =>
      g (w.1,w.2 (scalarTimeClamp d.T hT.le w.1)))
      ((volume.restrict (Ioc 0 d.T)).prod (ν : Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))) := by
  rw [timeOccupation,planarPathOccupation_eq_map] at hi
  have he : Measurable (fun w : ℝ × C(Icc (0:ℝ) d.T,ℝ×ℝ) =>
      (w.1,w.2 (scalarTimeClamp d.T hT.le w.1))) := by fun_prop
  exact ((integrable_map_measure hm.aestronglyMeasurable he.aemeasurable).mp hi).mono_measure
    (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)

include H

theorem drift_integrable (i : Fin 2) :
    Integrable (fun w : ℝ × C(Icc (0:ℝ) d.T,ℝ×ℝ) =>
      c.drift i (w.1,w.2 (scalarTimeClamp d.T hT.le w.1)))
      ((volume.restrict (Ioc 0 d.T)).prod (ν : Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))) :=
  sample_integrable (c.drift_measurable i) (H.drift i)

theorem covariance_integrable (k : Fin 3) :
    Integrable (fun w : ℝ × C(Icc (0:ℝ) d.T,ℝ×ℝ) =>
      c.covariance k (w.1,w.2 (scalarTimeClamp d.T hT.le w.1)))
      ((volume.restrict (Ioc 0 d.T)).prod (ν : Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))) :=
  sample_integrable (c.covariance_measurable k) (H.covariance k)

end Diffusion
end
end LSV.Interval
