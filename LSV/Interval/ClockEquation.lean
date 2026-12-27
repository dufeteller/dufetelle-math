/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ChangedCurve

/-!
# The same Fokker--Planck equation on a normalized clock

The scalar variance drift and all three covariance entries are
scaled together. Substitution holds even for pathwise integrals,
and will allow a return to the original time parameter.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

namespace InteriorEquation
variable (h : InteriorEquation P μ Q p C) (c : Clock)

theorem changed_generator (f : smoothCompactTests) (s : ℝ) (z : ℝ × ℝ) :
    (h.changed c).generator f (s,z) =
      d.planar p f (c.change.symm s,z) / c.speed (c.change.symm s) := by
  let w : Point := (c.change.symm s,z)
  let r := c.speed (c.change.symm s)
  change d.variance p w / r * (testDx (testDx f) z - testDx f z) / 2 +
    d.cross p w / r * testDy (testDx f) z + d.eta w^2 / r * testDy (testDy f) z / 2 +
    d.b w / r * testDy f z = d.planar p f w / r
  unfold Model.planar w
  dsimp only
  ring

theorem changed_evolution (he : PlanarEquation d μ p C)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (s : ℝ) (hs : s ∈ Icc 0 (c.change d.T)) :
    (∫ z, φ z ∂((h.changed c).law s : Measure (ℝ × ℝ))) =
      (∫ z, φ z ∂(μ : Measure (ℝ × ℝ))) +
      ∫ u in Ioc 0 s, ∫ z, (h.changed c).generator φ (u,z)
        ∂((h.changed c).law u : Measure (ℝ × ℝ)) := by
  let f : smoothCompactTests := ⟨φ,hφ,hc⟩
  let a := sliceAverage C (d.planar p f)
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
  have hi := (he f).2.2 _ (c.back hs)
  exact (sub_eq_iff_eq_add'.mp hi)

theorem exists_normalized (A : Target d) (he : PlanarEquation d μ p C)
    (h : InteriorEquation P μ Q p C) :
    ∃ c : Clock, (h.changed c).Equation := by
  obtain ⟨k,hk⟩ := h.coefficient_clock
  refine ⟨k,fun i => ?_,h.changed_norm k hk,h.changed_covariance k A,h.changed_evolution k he⟩
  rw [h.changed_entry]
  exact k.field_measurable (d.entries_measurable p h.measurable i)

end InteriorEquation
end
end LSV.Interval
