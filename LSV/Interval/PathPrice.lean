/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.StochasticEquation
import LSV.Interval.Calibration
import LSV.PlanarCompactTestLocalization
import LSV.LocalMartingaleInitialShift

/-!
# True martingality on the filtration of the weak solution

The exponential is harmonic for the physical generator. Its initial
moment and its constant expectations at all times are supplied by
the target scalar law. The local argument is the compact localization
used in LSV.Classical.OriginalGlobalPriceMartingale.
-/

open ProbabilityTheory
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
variable {h} (H : h.PathLaw L)
include H

theorem projected (t : Icc (0:ℝ) d.T) :
    (L : Measure (Paths d.T)).map (fun z => (z t).1) = (Q t.val : Measure ℝ) := by
  rw [← h.calibration _ t.2,ProbabilityMeasure.toMeasure_map,← H.marginal,
    Measure.map_map measurable_fst (ContinuousMap.measurable_eval t)]
  rfl

theorem local_price [Fact ((0:ℝ) ≤ d.T)] (hμ : P.Initial μ) :
    Locally (fun X => Martingale X (natural d L) (L : Measure _)) (natural d L)
      (fun t (z : Paths d.T) => exp (z t).1) (L : Measure _) := by
  let : Fact ((0:ℝ) ≤ (pathHorizon d.T).T) := ⟨d.T_pos.le⟩
  have hl := (pathHorizon d.T).planar_smooth_generator_local_martingale_of_compact_tests
    d.T_pos h.field L H.compact_integrable (fun φ hφ hc => H.martingale ⟨φ,hφ,hc⟩)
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
    have hh := H.marginal (origin d)
    change (L : Measure (Paths d.T)).map (fun z => z (origin d)) = (C 0 : Measure (ℝ × ℝ)) at hh
    rw [h.initial] at hh
    have gi : Integrable (fun z : ℝ × ℝ => exp z.1)
        ((L : Measure (Paths d.T)).map (fun z => z (origin d))) := hh.symm ▸ hμ.2.1
    exact (integrable_map_measure (by fun_prop : Measurable
      (fun z : ℝ × ℝ => exp z.1)).aestronglyMeasurable
        (ContinuousMap.measurable_eval _).aemeasurable).mp gi
  have hh := local_martingale_add_initial (L : Measure _) (natural d L) _ hl' _ ha hi
  simpa only [sub_add_cancel] using hh

omit H in
theorem true_price {A : Target d} {Z : ScalarRealization A μ}
    {h : InteriorEquation P μ Z.Q p C} (H : h.PathLaw L) (hμ : P.Initial μ) :
    Martingale (fun t (z : Paths d.T) => exp (z t).1) (natural d L) (L : Measure _) := by
  let : Fact ((0:ℝ) ≤ d.T) := ⟨d.T_pos.le⟩
  exact calibrated_price_martingale (L : Measure (Paths d.T)) (natural d L)
    (fun t z => (z t).1) (fun t => (ContinuousMap.measurable_eval t).fst)
    (fun t => Z.Q t.val) H.projected (fun t => (Z.price _ t.2).1)
    (fun s t _ => (Z.price _ t.2).2.trans (Z.price _ s.2).2.symm)
    (fun t => Real.continuous_exp.comp_stronglyMeasurable (state_adapted d L t).fst)
    (H.local_price hμ)

end PathLaw
end InteriorEquation
end
end LSV.Interval
