/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Clock

/-!
# The V5 curve on the normalized clock solves the linear equation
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


namespace Equation
variable (h : Equation H B μ Q p C)

include h in
theorem action_integrable (f : smoothCompactTests) :
    Integrable (d.action p f) (d.scalarModel.occupation p) := by
  obtain ⟨_,hl⟩ := h.limit
  have hi := (hl.current B H f).1
  apply (d.scalarModel.integrable_occupation h.measurable h.nonnegative _
    (d.action_measurable h.measurable f)).mpr
  apply hi.congr
  filter_upwards [hl.current_eq B H h.measurable f] with z hz
  rw [d.action_eq,mul_comm]
  exact hz

include h in
theorem action_slices (f : smoothCompactTests) :
    (∀ᵐ t ∂d.scalarModel.clock, Integrable (fun z => d.action p f (t,z))
      (C t : Measure (ℝ × ℝ))) ∧
    IntegrableOn (sliceAverage C (d.action p f)) (Icc 0 d.T) ∧
    ∀ t ∈ Icc 0 d.T, (∫ s in Ioc 0 t, sliceAverage C (d.action p f) s) =
      ∫ w in Model.past t, d.action p f w ∂d.scalarModel.occupation p :=
  d.scalarModel.disintegrate h.measurable h.nonnegative h.slices
    (d.action_measurable h.measurable f) (h.action_integrable f)

end Equation

namespace Equation
variable (h : Equation H B μ Q p C) (c : Clock)

theorem changed_generator (f : smoothCompactTests) (s : ℝ) (z : ℝ × ℝ) :
    (h.changed c).generator f (s,z) =
      d.action p f (c.change.symm s,z) / c.speed (c.change.symm s) := by
  let w : Point := (c.change.symm s,z)
  let r := c.speed (c.change.symm s)
  change d.variance p w / r * (dx (dx f) z - dx f z) / 2 +
    d.covariance p w / r * dy (dx f) z + d.eta w^2 / r * dy (dy f) z / 2 +
    d.b w / r * dy f z = d.action p f w / r
  unfold Data.action w
  dsimp only
  ring

theorem changed_evolution
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (s : ℝ) (hs : s ∈ Icc 0 (c.change d.T)) :
    (∫ z, φ z ∂((h.changed c).law s : Measure (ℝ × ℝ))) =
      (∫ z, φ z ∂(μ : Measure (ℝ × ℝ))) +
      ∫ u in Ioc 0 s, ∫ z, (h.changed c).generator φ (u,z)
        ∂((h.changed c).law u : Measure (ℝ × ℝ)) := by
  let f : smoothCompactTests := ⟨φ,hφ,hc⟩
  let a := sliceAverage C (d.action p f)
  have heq : (fun u => ∫ z, (h.changed c).generator φ (u,z)
      ∂((h.changed c).law u : Measure (ℝ × ℝ))) =ᵐ[volume.restrict (Ioc 0 s)] c.rate a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' : u ∈ Icc 0 (c.change d.T) := ⟨hu.1.le,hu.2.trans hs.2⟩
    change (∫ z, (h.changed c).generator f (u,z) ∂((h.changed c).law u : Measure (ℝ × ℝ))) = _
    rw [h.changed_law c hu']
    simp only [h.changed_generator c f,integral_div]
    rfl
  rw [h.changed_law c hs,integral_congr_ae heq,c.substitution measurableSet_Ioc,
    c.change.preimage_Ioc,c.inverse_zero]
  have hi := h.balance f _ (c.back hs)
  rw [← (h.action_slices f).2.2 _ (c.back hs)] at hi
  exact hi

theorem exists_normalized
    (h : Equation H B μ Q p C) :
    ∃ c : Clock, (h.changed c).Equation := by
  obtain ⟨k,hk⟩ := h.coefficient_clock
  refine ⟨k,fun i => ?_,h.changed_norm k hk,h.changed_covariance k,h.changed_evolution k⟩
  rw [h.changed_entry]
  exact k.field_measurable (d.entries_measurable p h.measurable i)

end Equation
end
end LSV.Calibration.V5
