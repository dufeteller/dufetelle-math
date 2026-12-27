/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Changed

/-!
# The normalized CIR curve solves the linear equation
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

include h in
theorem action_integrable (f : smoothCompactTests) :
    Integrable (Physical.action D P h.p f) ((D.model P).occupation h.p) := by
  have hi := (h.current f).1
  apply ((D.model P).integrable_occupation h.measurable h.nonnegative _
    (Physical.action_measurable D P h.measurable f)).mpr
  apply hi.congr
  filter_upwards [h.current_eq f] with z hz
  rw [Physical.action_eq,mul_comm]
  exact hz

include h in
theorem action_slices (f : smoothCompactTests) :
    (∀ᵐ t ∂(D.model P).clock, Integrable (fun z => Physical.action D P h.p f (t,z))
      (h.ν t : Measure (ℝ × ℝ))) ∧
    IntegrableOn (sliceAverage h.ν (Physical.action D P h.p f)) (Icc 0 D.T) ∧
    ∀ t ∈ Icc 0 D.T, (∫ s in Ioc 0 t, sliceAverage h.ν (Physical.action D P h.p f) s) =
      ∫ w in Model.past t, Physical.action D P h.p f w ∂(D.model P).occupation h.p :=
  (D.model P).disintegrate h.measurable h.nonnegative h.slices
    (Physical.action_measurable D P h.measurable f) (h.action_integrable f)

variable (c : Clock)

theorem changed_generator (f : smoothCompactTests) (s : ℝ) (z : ℝ × ℝ) :
    (h.changed c).generator f (s,z) =
      Physical.action D P h.p f (c.change.symm s,z) / c.speed (c.change.symm s) := by
  let w : Point := (c.change.symm s,z)
  let r := c.speed (c.change.symm s)
  change Physical.price D h.p w / r * (dx (dx f) z - dx f z) / 2 +
    Physical.covariance D P h.p w / r * dy (dx f) z + (D.data P).eta w^2 / r * dy (dy f) z / 2 +
    (D.data P).b w / r * dy f z = Physical.action D P h.p f w / r
  unfold Physical.action w
  dsimp only
  ring

theorem changed_evolution (hφ : V5.Tests.Core φ)
    (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (s : ℝ) (hs : s ∈ Icc 0 (c.change D.T)) :
    (∫ z, g z ∂((h.changed c).law s : Measure (ℝ × ℝ))) =
      (∫ z, g z ∂(μ : Measure (ℝ × ℝ))) +
      ∫ u in Ioc 0 s, ∫ z, (h.changed c).generator g (u,z)
        ∂((h.changed c).law u : Measure (ℝ × ℝ)) := by
  let f : smoothCompactTests := ⟨g,hg,hc⟩
  let a := sliceAverage h.ν (Physical.action D P h.p f)
  have heq : (fun u => ∫ z, (h.changed c).generator g (u,z)
      ∂((h.changed c).law u : Measure (ℝ × ℝ))) =ᵐ[volume.restrict (Ioc 0 s)] c.rate a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' : u ∈ Icc 0 (c.change D.T) := ⟨hu.1.le,hu.2.trans hs.2⟩
    change (∫ z, (h.changed c).generator f (u,z) ∂((h.changed c).law u : Measure (ℝ × ℝ))) = _
    rw [h.changed_law c hu']
    simp only [h.changed_generator c f,integral_div]
    rfl
  rw [h.changed_law c hs,integral_congr_ae heq,c.substitution measurableSet_Ioc,
    c.change.preimage_Ioc,c.inverse_zero]
  have hi := h.balance hφ f (c.back hs)
  rw [← (h.action_slices f).2.2 _ (c.back hs)] at hi
  exact hi

theorem exists_normalized
    (h : F.Limit) (hφ : V5.Tests.Core φ) :
    ∃ c : Clock, (h.changed c).Equation := by
  obtain ⟨k,hk⟩ := h.coefficient_clock
  refine ⟨k,fun i => ?_,h.changed_norm k hk,h.changed_covariance k,h.changed_evolution k hφ⟩
  rw [h.changed_entry]
  exact k.field_measurable (Physical.entries_measurable D P h.p h.measurable i)

end Limit

end Sequence

end
end LSV.Calibration.CIR
