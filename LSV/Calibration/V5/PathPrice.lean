/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.StochasticEquation
import LSV.Interval.PathPrice

/-!
# The exponential price is a true martingale on the physical path law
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

open LSV.Interval (pathHorizon calibrated_price_martingale)

namespace Equation
variable (h : Equation H B μ Q p C)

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

theorem projected (t : Icc (0:ℝ) d.T) :
    (L : Measure (Paths d.T)).map (fun z => (z t).1) = (Q t.val : Measure ℝ) := by
  rw [← h.price _ t.2,ProbabilityMeasure.toMeasure_map,← W₀.marginal,
    Measure.map_map measurable_fst (ContinuousMap.measurable_eval t)]
  rfl

theorem local_price [Fact ((0:ℝ) ≤ d.T)] (hμ : P.Initial μ) :
    Locally (fun X => Martingale X (natural d L) (L : Measure _)) (natural d L)
      (fun t (z : Paths d.T) => exp (z t).1) (L : Measure _) := by
  let : Fact ((0:ℝ) ≤ (pathHorizon d.T).T) := ⟨d.T_pos.le⟩
  have hl := (pathHorizon d.T).planar_smooth_generator_local_martingale_of_compact_tests
    d.T_pos h.field L W₀.compact_integrable (fun φ hφ hc => W₀.martingale ⟨φ,hφ,hc⟩)
    (fun z => exp z.1) (by fun_prop)
  have he : h.field.pathGeneratorCompensated (fun z => exp z.1) d.T d.T_pos.le =
      fun t z => exp (z t).1 - exp (z (origin d)).1 := by
    funext t z
    simp only [PlanarCoefficientField.pathGeneratorCompensated,planarPathCoefficientIntegral,
      h.exponential,integral_zero,sub_zero,origin]
  have hl' : Locally (fun X => Martingale X (natural d L) (L : Measure _)) (natural d L)
      (h.field.pathGeneratorCompensated (fun z => exp z.1) d.T d.T_pos.le)
      (L : Measure (Paths d.T)) := hl
  rw [he] at hl'
  have ha : StronglyMeasurable[natural d L ⊥] (fun z : Paths d.T => exp (z (origin d)).1) :=
    Real.continuous_exp.comp_stronglyMeasurable (state_adapted d L ⊥).fst
  have hi : Integrable (fun z : Paths d.T => exp (z (origin d)).1) (L : Measure _) := by
    have hh := W₀.marginal (origin d)
    change (L : Measure (Paths d.T)).map (fun z => z (origin d)) = (C 0 : Measure (ℝ × ℝ)) at hh
    rw [h.start] at hh
    have gi : Integrable (fun z : ℝ × ℝ => exp z.1)
        ((L : Measure (Paths d.T)).map (fun z => z (origin d))) := hh.symm ▸ hμ.2.1
    exact (integrable_map_measure (by fun_prop : Measurable
      (fun z : ℝ × ℝ => exp z.1)).aestronglyMeasurable
        (ContinuousMap.measurable_eval _).aemeasurable).mp gi
  have hh := local_martingale_add_initial (L : Measure _) (natural d L) _ hl' _ ha hi
  simpa only [sub_add_cancel] using hh

theorem true_price (hμ : P.Initial μ)
    (price : ∀ t ∈ Icc 0 d.T, Integrable Real.exp (Q t : Measure ℝ) ∧
        (∫ x, Real.exp x ∂(Q t : Measure ℝ)) = ∫ x, Real.exp x ∂(Q 0 : Measure ℝ)) :
    Martingale (fun t (z : Paths d.T) => exp (z t).1) (natural d L) (L : Measure _) := by
  let : Fact ((0:ℝ) ≤ d.T) := ⟨d.T_pos.le⟩
  exact calibrated_price_martingale (L : Measure (Paths d.T)) (natural d L)
    (fun t z => (z t).1) (fun t => (ContinuousMap.measurable_eval t).fst)
    (fun t => Q t.val) W₀.projected (fun t => (price _ t.2).1)
    (fun s t _ => (price _ t.2).2.trans (price _ s.2).2.symm)
    (fun t => Real.continuous_exp.comp_stronglyMeasurable (state_adapted d L t).fst)
    (W₀.local_price hμ)

end PathLaw
end Equation
end
end LSV.Calibration.V5
