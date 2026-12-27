/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Clock

/-!
# Time change and positive semidefinite covariance up to the degenerate edge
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

variable (c : Clock)

def changed (h : F.Limit) (c : Clock) :
    LinearCurve (c.change_pos D.pos) μ where
  law s := h.ν (projIcc 0 D.T D.pos.le (c.change.symm s))
  continuous := h.continuous.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc.comp c.change.symm.continuous))
    (fun s => (projIcc 0 D.T D.pos.le (c.change.symm s)).property)
  initial := by
    rw [c.inverse_zero,projIcc_of_mem D.pos.le (left_mem_Icc.mpr D.pos.le)]
    exact h.start
  density w := (D.model P).extended h.p (c.change.symm w.1,w.2)
  measurable := ((D.model P).extended_measurable h.measurable).comp
    ((c.change.symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  nonnegative w := (D.model P).extended_nonnegative h.nonnegative _
  density_slices := by
    have hh := c.transfer_ae (T := D.T) h.slices
    filter_upwards [hh,ae_restrict_mem measurableSet_Icc] with s hs ht
    rw [projIcc_of_mem _ (c.back ht),hs,(D.model P).sliceLaw_extended]
  A := c.field (Physical.price D h.p)
  M := c.field (Physical.covariance D P h.p)
  E := c.field (fun w => (D.data P).eta w^2)
  drift := c.field (D.data P).b

theorem changed_law {s : ℝ} (hs : s ∈ Icc 0 (c.change D.T)) :
    (h.changed c).law s = h.ν (c.change.symm s) := by
  change h.ν (projIcc _ _ _ (c.change.symm s)) = _
  rw [projIcc_of_mem _ (c.back hs)]

theorem changed_entry (i : Fin 4) :
    (h.changed c).generatorCoefficientVector i = c.field (Physical.entries D P h.p i) := by
  fin_cases i <;> rfl

theorem changed_norm
    (hh : ∀ᵐ t ∂(D.model P).clock, ∀ i : Fin 4,
      Integrable (fun z => Physical.entries D P h.p i (t,z)) (h.ν t : Measure (ℝ × ℝ)) ∧
      (∫ z, ‖Physical.entries D P h.p i (t,z)‖ ∂(h.ν t : Measure (ℝ × ℝ))) ≤ c.speed t) :
    ∀ᵐ s ∂compactTimeMeasure (c.change D.T), ∀ i,
      Integrable (fun z => (h.changed c).generatorCoefficientVector i (s,z))
        ((h.changed c).law s : Measure (ℝ × ℝ)) ∧
      (∫ z, ‖(h.changed c).generatorCoefficientVector i (s,z)‖
        ∂((h.changed c).law s : Measure (ℝ × ℝ))) ≤ 1 := by
  filter_upwards [c.transfer_ae (T := D.T) hh,ae_restrict_mem measurableSet_Icc] with s hs ht
  intro i
  rw [h.changed_law c ht,h.changed_entry]
  exact c.normalized (hs i).1 (hs i).2

theorem changed_covariance :
    ∀ᵐ s ∂compactTimeMeasure (c.change D.T), ∀ᵐ z ∂((h.changed c).law s : Measure (ℝ × ℝ)),
      ∀ u v : ℝ, 0 ≤ (h.changed c).A (s,z)*u^2 + 2*(h.changed c).M (s,z)*u*v +
        (h.changed c).E (s,z)*v^2 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [h.changed_law c hs]
  have ht := c.back hs
  filter_upwards [h.lives _] with z hz
  let w : Point := (c.change.symm s,z)
  have he : 0 ≤ Physical.price D h.p w :=
    div_nonneg (mul_nonneg (D.H.positive.trans_le (D.H.bounds _ ht z.1).1).le hz)
      (Physical.mean_pos _ _).le
  have hr : |(D.data P).rho w| ≤ 1 := (D.bound _ ht z.1).trans D.strict.le
  have hr' : 0 ≤ 1 - (D.data P).rho w ^ 2 := by nlinarith [sq_abs ((D.data P).rho w),abs_nonneg ((D.data P).rho w)]
  intro u v
  let r := c.speed (c.change.symm s)
  change 0 ≤ Physical.price D h.p w / r * u^2 + 2 * (Physical.covariance D P h.p w / r) * u * v +
    (D.data P).eta w^2 / r * v^2
  have hp : 0 < r := c.speed_pos _
  have hx : 0 ≤ ((sqrt (Physical.price D h.p w)*u + (D.data P).rho w*(D.data P).eta w*v)^2 +
    (1-(D.data P).rho w^2)*((D.data P).eta w*v)^2)/r := by positivity
  apply hx.trans_eq
  unfold Physical.covariance
  field_simp
  linear_combination u^2 * Real.sq_sqrt he

end Limit

end Sequence

end
end LSV.Calibration.CIR
