/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space

/-! Removing a strictly positive weight locally on an open set. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- A locally positive continuous density and divisor can be removed
on every compact subset of their common open positive region. -/
theorem locallyIntegrableOn_div_of_weighted_memLp_two
    {X : Type*} [MeasurableSpace X] [MetricSpace X] [LocallyCompactSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {U : Set X} (hU : IsOpen U) (d r f : X → ℝ) (hd : Measurable d) (hr : Measurable r)
    (hd₀ : ∀ x, 0 ≤ d x) (hdC : ContinuousOn d U) (hrC : ContinuousOn r U)
    (hPos : ∀ x ∈ U, 0 < d x ∧ 0 < r x)
    (hf : MemLp f 2 (μ.withDensity (fun x => ENNReal.ofReal (d x)))) :
    LocallyIntegrableOn (fun x => f x/r x) U μ := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro C hCU hC
  by_cases hEmpty : C = ∅
  · simp [hEmpty]
  have hsm : MeasurableSet C := hC.isClosed.measurableSet
  let ν := μ.withDensity (fun x => ENNReal.ofReal (d x))
  have hFinite : ν C < ∞ := by
    rw [withDensity_apply _ hsm]
    obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hdC.mono hCU)
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal B) ?_).trans_lt ?_
    · filter_upwards [ae_restrict_mem hsm] with z hz
      refine ENNReal.ofReal_le_ofReal ?_
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hd₀ z)] using hB z hz
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC.measure_lt_top
  let : IsFiniteMeasure (ν.restrict C) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hfC : MemLp f 2 (ν.restrict C) := hf.restrict C
  have hInt : Integrable f (ν.restrict C) := hfC.integrable (by norm_num)
  let w x := d x*r x
  obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hEmpty)
    ((hdC.mul hrC).mono hCU)
  have hx₀' := hPos x₀ (hCU hx₀)
  have hw₀ : 0 < w x₀ := mul_pos hx₀'.1 hx₀'.2
  have hwM : Measurable w := hd.mul hr
  have hDiv : Integrable (fun x => f x / w x) (ν.restrict C) := by
    simp_rw [div_eq_mul_inv]
    refine hInt.mul_bdd hwM.inv.aestronglyMeasurable (c := (w x₀)⁻¹) ?_
    filter_upwards [ae_restrict_mem hsm] with x hx
    have hle : w x₀ ≤ w x := hmin hx
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hw₀.le.trans hle))]
    exact inv_anti₀ hw₀ hle
  change IntegrableOn (fun x => f x/r x) C μ
  rw [show ν.restrict C = (μ.restrict C).withDensity (fun x => ENNReal.ofReal (d x)) from
    restrict_withDensity hsm _] at hDiv
  have H := (integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hDiv
  refine H.congr ?_
  filter_upwards [ae_restrict_mem hsm] with x hx
  have hx' := hPos x (hCU hx)
  change (ENNReal.ofReal (d x)).toReal • (f x / w x) = f x/r x
  rw [ENNReal.toReal_ofReal (hd₀ x), smul_eq_mul]
  dsimp only [w]
  field_simp [hx'.1.ne', hx'.2.ne']

end DufetelleMath.MeasureTheory
