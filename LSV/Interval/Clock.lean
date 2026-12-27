/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# An increasing clock for time-integrable coefficient budgets

Add the identity to the primitive of a nonnegative integrable
function. The substitution theorem follows by testing half-open
intervals. The inverse never requires a pointwise derivative.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

structure Clock where
  extra : ℝ → ℝ
  measurable : Measurable extra
  integrable : Integrable extra volume
  nonnegative : ∀ t, 0 ≤ extra t

namespace Clock
variable (c : Clock)

def speed (t : ℝ) := 1 + c.extra t

theorem speed_pos (t : ℝ) : 0 < c.speed t :=
  add_pos_of_pos_of_nonneg zero_lt_one (c.nonnegative t)

theorem speed_measurable : Measurable c.speed := measurable_const.add c.measurable

def elapsed (t : ℝ) := t + ∫ s in (0:ℝ)..t, c.extra s

theorem monotone_gap {s t : ℝ} (hst : s ≤ t) :
    t - s ≤ c.elapsed t - c.elapsed s := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (c.integrable.intervalIntegrable (a := 0) (b := s)) (c.integrable.intervalIntegrable (b := t))
  have hi := intervalIntegral.integral_nonneg (μ := volume) hst (fun u _ => c.nonnegative u)
  unfold elapsed
  linarith

theorem elapsed_zero : c.elapsed 0 = 0 := by simp [elapsed]

theorem strict : StrictMono c.elapsed := by
  intro s t h
  exact sub_pos.mp ((sub_pos.mpr h).trans_le (c.monotone_gap h.le))

theorem onto : Function.Surjective c.elapsed := by
  intro y
  have hc : Continuous c.elapsed := continuous_id.add (c.integrable.continuous_primitive 0)
  have he : c.elapsed (min y 0) ≤ y := by
    have hh := c.monotone_gap (min_le_right y 0)
    rw [c.elapsed_zero] at hh
    linarith [min_le_left y (0:ℝ)]
  have he' : y ≤ c.elapsed (max y 0) := by
    have hh := c.monotone_gap (le_max_right y 0)
    rw [c.elapsed_zero] at hh
    linarith [le_max_left y (0:ℝ)]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc ((min_le_left y 0).trans (le_max_left y 0))
    hc.continuousOn ⟨he,he'⟩
  exact ⟨x,hx⟩

def change := StrictMono.orderIsoOfSurjective c.elapsed c.strict c.onto

@[simp] theorem change_zero : c.change 0 = 0 := c.elapsed_zero
@[simp] theorem inverse_zero : c.change.symm 0 = 0 := by
  apply c.change.injective
  simp

theorem change_pos {T : ℝ} (ht : 0 < T) : 0 < c.change T := by
  simpa only [c.change_zero] using c.change.strictMono ht

def weighted := (volume : Measure ℝ).withDensity (fun s => ENNReal.ofReal (c.speed s))

theorem interval {s t : ℝ} (h : s ≤ t) :
    c.weighted (Ioc s t) = ENNReal.ofReal (c.change t - c.change s) := by
  have hi : IntegrableOn c.speed (Ioc s t) :=
    (integrable_const _).fun_add c.integrable.restrict
  rw [weighted,withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u => (c.speed_pos u).le),
    ← intervalIntegral.integral_of_le h]
  have he := intervalIntegral.integral_add_adjacent_intervals
    (c.integrable.intervalIntegrable (a := 0) (b := s)) (c.integrable.intervalIntegrable (b := t))
  change ENNReal.ofReal (∫ u in s..t, 1 + c.extra u) =
    ENNReal.ofReal (c.elapsed t - c.elapsed s)
  rw [intervalIntegral.integral_add intervalIntegrable_const c.integrable.intervalIntegrable,
    intervalIntegral.integral_const,smul_eq_mul,mul_one]
  congr 1
  unfold elapsed
  linarith

theorem push : MeasurePreserving c.change c.weighted volume := by
  refine ⟨c.change.continuous.measurable,Eq.symm (Measure.ext_of_Ioc _ _ ?_)⟩
  intro s t h
  rw [Real.volume_Ioc,Measure.map_apply c.change.continuous.measurable measurableSet_Ioc,
    c.change.preimage_Ioc,c.interval (c.change.symm.monotone h.le),
    c.change.apply_symm_apply,c.change.apply_symm_apply]

end Clock
end
end LSV.Interval
