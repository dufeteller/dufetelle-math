/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PhysicalOccupation
import LSV.Calibration.CIR.Clock
import LSV.Interval.ChangedCurve
import LSV.Interval.SobolevExistence

/-!
# A common time change for all four coefficients on the half-plane
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (Point Cylinder measurable_cylinderPoint)


open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}

namespace Reference
variable (F : Reference D P μ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Curve
variable {F} (h : F.Curve)

theorem entries (h : F.Curve) (i : Fin 4) :
    Integrable (Physical.entries D P h.p i) ((D.model P).occupation h.p) := by
  obtain ⟨hv,hb,he,hc⟩ := h.characteristics
  fin_cases i
  · exact hv
  · exact hc
  · exact he
  · exact hb

theorem coefficient_clock (h : F.Curve) :
    ∃ c : Clock, ∀ᵐ t ∂(D.model P).clock, ∀ i : Fin 4,
      Integrable (fun z => Physical.entries D P h.p i (t,z)) (h.ν t : Measure (ℝ × ℝ)) ∧
      (∫ z, ‖Physical.entries D P h.p i (t,z)‖ ∂(h.ν t : Measure (ℝ × ℝ))) ≤ c.speed t := by
  have hm : Measurable (Physical.budget D P h.p) :=
    Finset.measurable_fun_sum _ fun i _ => (Physical.entries_measurable D P h.p h.measurable i).norm
  have hi : Integrable (Physical.budget D P h.p) ((D.model P).occupation h.p) :=
    integrable_finsetSum _ fun i _ => (h.entries i).norm
  obtain ⟨hs,hg,_⟩ := (D.model P).disintegrate h.measurable h.nonnegative h.slices hm hi
  let G := (Icc 0 D.T).indicator (sliceAverage h.ν (Physical.budget D P h.p))
  have hG : Integrable G volume := hg.integrable_indicator measurableSet_Icc
  have ha := hG.aestronglyMeasurable
  let c : Clock := ⟨fun t => |ha.mk G t|,ha.measurable_mk.norm,
    (hG.congr ha.ae_eq_mk).abs,fun _ => abs_nonneg _⟩
  refine ⟨c,?_⟩
  filter_upwards [hs,ae_restrict_of_ae ha.ae_eq_mk,ae_restrict_mem measurableSet_Icc]
    with t ht he ht'
  intro i
  have hj : Integrable (fun z => Physical.entries D P h.p i (t,z)) (h.ν t : Measure (ℝ × ℝ)) :=
    ht.mono' ((Physical.entries_measurable D P h.p h.measurable i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun z => Physical.entry_bound D P h.p i (t,z))
  refine ⟨hj,(integral_mono hj.norm ht (fun z => Physical.entry_bound D P h.p i (t,z))).trans ?_⟩
  change sliceAverage h.ν (Physical.budget D P h.p) t ≤ 1 + |ha.mk G t|
  rw [← he,show G t = _ from indicator_of_mem ht' _]
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

end Curve

end Reference

end
end LSV.Calibration.CIR
