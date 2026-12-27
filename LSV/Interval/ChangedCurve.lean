/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.CoefficientClock
import LSV.Interval.LinearCurve

/-!
# Transporting the selected law and the covariance to the new time

The density of each spatial slice is composed with the inverse clock,
without a Jacobian. Every generator coefficient is divided by the speed.
The law is clamped only outside the finite time horizon.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

theorem Clock.back (c : Clock) {T s : ℝ} (hs : s ∈ Icc 0 (c.change T)) :
    c.change.symm s ∈ Icc 0 T := by
  constructor
  · simpa only [c.inverse_zero] using c.change.symm.monotone hs.1
  simpa only [c.change.symm_apply_apply] using c.change.symm.monotone hs.2

namespace InteriorEquation
variable (h : InteriorEquation P μ Q p C) (c : Clock)

def changed (h : InteriorEquation P μ Q p C) (c : Clock) :
    LinearCurve (c.change_pos d.T_pos) μ where
  law s := C (projIcc 0 d.T d.T_pos.le (c.change.symm s))
  continuous := h.continuous.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc.comp c.change.symm.continuous))
    (fun s => (projIcc 0 d.T d.T_pos.le (c.change.symm s)).property)
  initial := by
    rw [c.inverse_zero,projIcc_of_mem d.T_pos.le (left_mem_Icc.mpr d.T_pos.le)]
    exact h.initial
  density w := d.extended p (c.change.symm w.1,w.2)
  measurable := (d.extended_measurable h.measurable).comp
    ((c.change.symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  nonnegative w := d.extended_nonnegative h.nonnegative _
  density_slices := by
    have hh := c.transfer_ae (T := d.T) h.density
    filter_upwards [hh,ae_restrict_mem measurableSet_Icc] with s hs ht
    rw [projIcc_of_mem _ (c.back ht),hs,d.sliceLaw_extended]
  A := c.field (d.variance p)
  M := c.field (d.cross p)
  E := c.field (fun w => d.eta w^2)
  drift := c.field d.b

theorem changed_law {s : ℝ} (hs : s ∈ Icc 0 (c.change d.T)) :
    (h.changed c).law s = C (c.change.symm s) := by
  change C (projIcc _ _ _ (c.change.symm s)) = _
  rw [projIcc_of_mem _ (c.back hs)]

theorem changed_entry (i : Fin 4) :
    (h.changed c).generatorCoefficientVector i = c.field (d.entries p i) := by
  fin_cases i <;> rfl

theorem changed_norm
    (hh : ∀ᵐ t ∂d.clock, ∀ i : Fin 4,
      Integrable (fun z => d.entries p i (t,z)) (C t : Measure (ℝ × ℝ)) ∧
      (∫ z, ‖d.entries p i (t,z)‖ ∂(C t : Measure (ℝ × ℝ))) ≤ c.speed t) :
    ∀ᵐ s ∂compactTimeMeasure (c.change d.T), ∀ i,
      Integrable (fun z => (h.changed c).generatorCoefficientVector i (s,z))
        ((h.changed c).law s : Measure (ℝ × ℝ)) ∧
      (∫ z, ‖(h.changed c).generatorCoefficientVector i (s,z)‖
        ∂((h.changed c).law s : Measure (ℝ × ℝ))) ≤ 1 := by
  filter_upwards [c.transfer_ae (T := d.T) hh,ae_restrict_mem measurableSet_Icc] with s hs ht
  intro i
  rw [h.changed_law c ht,h.changed_entry]
  exact c.normalized (hs i).1 (hs i).2

theorem changed_covariance (A : Target d) :
    ∀ᵐ s ∂compactTimeMeasure (c.change d.T), ∀ᵐ z ∂((h.changed c).law s : Measure (ℝ × ℝ)),
      ∀ u v : ℝ, 0 ≤ (h.changed c).A (s,z)*u^2 + 2*(h.changed c).M (s,z)*u*v +
        (h.changed c).E (s,z)*v^2 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [h.changed_law c hs]
  have ht := c.back hs
  filter_upwards [h.lives _ ht] with z hz
  let w : Point := (c.change.symm s,z)
  have he : 0 < d.variance p w :=
    d.effective_positive A p (z := cylinderPoint w) ⟨ht,hz⟩
  have hr : |d.rho w| ≤ 1 := (d.correlation _ ht z.1 _ hz).trans d.rho_lt.le
  have hr' : 0 ≤ 1 - d.rho w ^ 2 := by nlinarith [sq_abs (d.rho w),abs_nonneg (d.rho w)]
  intro u v
  let r := c.speed (c.change.symm s)
  change 0 ≤ d.variance p w / r * u^2 + 2 * (d.cross p w / r) * u * v +
    d.eta w^2 / r * v^2
  have hp : 0 < r := c.speed_pos _
  have hx : 0 ≤ ((sqrt (d.variance p w)*u + d.rho w*d.eta w*v)^2 +
    (1-d.rho w^2)*(d.eta w*v)^2)/r := by positivity
  apply hx.trans_eq
  unfold Model.cross
  field_simp
  linear_combination u^2 * Real.sq_sqrt he.le

end InteriorEquation
end
end LSV.Interval
