/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.StochasticEquation
import LSV.Interval.PathPrice

/-!
# The exponential of the physical price coordinate is a true martingale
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

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)


open LSV.Interval (calibrated_price_martingale)
theorem exponential (w : Point) :
    h.field.generator (fun z => exp z.1) w = 0 := by
  have hx : partialX (fun z => exp z.1) = fun z => exp z.1 := by
    funext z
    unfold partialX
    rw [fderiv_exp (by fun_prop)]
    simp [fderiv_fst]
  have hy : partialY (fun z => exp z.1) = fun _ => 0 := by
    funext z
    unfold partialY
    rw [fderiv_exp (by fun_prop)]
    simp [fderiv_fst]
  rw [PlanarCoefficientField.generator_formula]
  simp only [hx,hy]
  simp only [partialY]
  norm_num [field]
  ring

namespace PathLaw
variable {h} (W₀ : h.PathLaw L)
include W₀

theorem projected (t : Icc (0:ℝ) D.T) :
    (L : Measure (Paths D.T)).map (fun z => (z t).1) = (F.Z.Q t.val : Measure ℝ) := by
  rw [← h.price _ t.2,ProbabilityMeasure.toMeasure_map,← W₀.marginal,
    Measure.map_map measurable_fst (ContinuousMap.measurable_eval t)]
  rfl

theorem local_price [Fact ((0:ℝ) ≤ D.T)] (hμ : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ))) :
    Locally (fun X => Martingale X (natural D L) (L : Measure _)) (natural D L)
      (fun t (z : Paths D.T) => exp (z t).1) (L : Measure _) := by
  let : Fact ((0:ℝ) ≤ (pathHorizon D.T).T) := ⟨D.pos.le⟩
  have hl := (pathHorizon D.T).planar_smooth_generator_local_martingale_of_compact_tests
    D.pos h.field L W₀.compact_integrable (fun g hg hc => W₀.martingale ⟨g,hg,hc⟩)
    (fun z => exp z.1) (by fun_prop)
  have he : h.field.pathGeneratorCompensated (fun z => exp z.1) D.T D.pos.le =
      fun t z => exp (z t).1 - exp (z (origin D)).1 := by
    funext t z
    simp only [PlanarCoefficientField.pathGeneratorCompensated,planarPathCoefficientIntegral,
      h.exponential,MeasureTheory.integral_zero,sub_zero,origin]
  have hl' : Locally (fun X => Martingale X (natural D L) (L : Measure _)) (natural D L)
      (h.field.pathGeneratorCompensated (fun z => exp z.1) D.T D.pos.le)
      (L : Measure (Paths D.T)) := hl
  rw [he] at hl'
  have ha : StronglyMeasurable[natural D L ⊥] (fun z : Paths D.T => exp (z (origin D)).1) :=
    Real.continuous_exp.comp_stronglyMeasurable (state_adapted (D.data P) L (origin D)).fst
  have hi : Integrable (fun z : Paths D.T => exp (z (origin D)).1) (L : Measure _) := by
    have hh := W₀.marginal (origin D)
    change (L : Measure (Paths D.T)).map (fun z => z (origin D)) = (h.ν 0 : Measure (ℝ × ℝ)) at hh
    rw [h.start] at hh
    have gi : Integrable (fun z : ℝ × ℝ => exp z.1)
        ((L : Measure (Paths D.T)).map (fun z => z (origin D))) := hh.symm ▸ hμ
    exact (integrable_map_measure (by fun_prop : Measurable
      (fun z : ℝ × ℝ => exp z.1)).aestronglyMeasurable
        (ContinuousMap.measurable_eval _).aemeasurable).mp gi
  have hh := local_martingale_add_initial (L : Measure _) (natural D L) _ hl' _ ha hi
  simpa only [sub_add_cancel] using hh

private theorem true_price_of_marginals (hμ : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (price : ∀ t ∈ Icc 0 D.T, Integrable Real.exp (F.Z.Q t : Measure ℝ) ∧
        (∫ x, Real.exp x ∂(F.Z.Q t : Measure ℝ)) = ∫ x, Real.exp x ∂(F.Z.Q 0 : Measure ℝ)) :
    Martingale (fun t (z : Paths D.T) => exp (z t).1) (natural D L) (L : Measure _) := by
  let : Fact ((0:ℝ) ≤ D.T) := ⟨D.pos.le⟩
  exact calibrated_price_martingale (L : Measure (Paths D.T)) (natural D L)
    (fun t z => (z t).1) (fun t => (ContinuousMap.measurable_eval t).fst)
    (fun t => F.Z.Q t.val) W₀.projected (fun t => (price _ t.2).1)
    (fun s t _ => (price _ t.2).2.trans (price _ s.2).2.symm)
    (fun t => Real.continuous_exp.comp_stronglyMeasurable (state_adapted (D.data P) L t).fst)
    (W₀.local_price hμ)


theorem true_price (hμ : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ))) :
    Martingale (fun t (z : Paths D.T) => exp (z t).1) (natural D L) (L : Measure _) := by
  apply W₀.true_price_of_marginals hμ
  have hi : Integrable Real.exp (F.Z.Q 0 : Measure ℝ) := by
    rw [F.Z.initial_price,ProbabilityMeasure.toMeasure_map]
    exact (integrable_map_measure continuous_exp.aestronglyMeasurable
      measurable_fst.aemeasurable).mpr hμ
  let H := D.target P
  have hlo := H.bounds 0 ⟨le_rfl,D.pos.le⟩ 0
  have hhi := H.amin_pos.le.trans (hlo.1.trans hlo.2)
  refine scalar_gaussian_price_expectation F.Z.Q D.a D.a D.T H.amax D.pos.le
    D.H.measurable hhi ?_ (H.elliptic.score_density F.equation) (H.gaussian F.equation) hi
  intro t ht x
  have hh := H.bounds _ ht x
  rw [abs_of_nonneg (show 0 ≤ D.a (t,x) from H.amin_pos.le.trans hh.1)]
  exact hh.2

end PathLaw

end Limit

end Sequence

end
end LSV.Calibration.CIR
