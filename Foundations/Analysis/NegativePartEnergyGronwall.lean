/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeEnergyOperator
import Foundations.Analysis.VolterraComparison

/-! A zero negative-part energy budget implies positivity of the pivot trace. -/

open Filter MeasureTheory Set
open scoped ENNReal
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A continuous square-integrable trajectory is nonnegative at every
time if its negative-part energy satisfies the zero-initial Gronwall bound. -/
theorem ae_nonneg_of_negativePartEnergy_gronwall {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (u : C(Icc (0 : ℝ) T,Lp ℝ 2 μ))
    (h : ∀ t ∈ Icc (0 : ℝ) T, ‖Lp.negPart (u (clampTimeInterval hT t))‖^2 ≤
      C*(∫ s in Ioc 0 t, ‖Lp.negPart (u (clampTimeInterval hT s))‖^2)) :
    ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂μ, 0 ≤ u t x := by
  let E (t : ℝ) := ‖Lp.negPart (u (clampTimeInterval hT t))‖^2
  have hc : Continuous E := ((Lp.continuous_negPart.comp (u.continuous.comp (clampTimeInterval hT).continuous)).norm).pow 2
  have hNorm (v : Lp ℝ 2 μ) : ‖Lp.negPart v‖ ≤ ‖v‖ := by
    suffices ‖Lp.negPart v‖ ≤ 1*‖v‖ by simpa only [one_mul] using this
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_negPart_eq_max v] with x hx
    rw [hx,one_mul,Real.norm_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hB : BddAbove (E '' Icc 0 T) := by
    refine ⟨‖u‖^2,?_⟩
    rintro y ⟨t,_,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((hNorm _).trans (ContinuousMap.norm_coe_le_norm u _)) 2
  have he := LSV.volterra_fractional_power_zero E T C 0 (by norm_num) hT hC hc.measurable
    (fun t _ => sq_nonneg _) hB (by
      intro t ht
      rw [intervalIntegral.integral_of_le ht.1]
      simpa only [neg_zero,Real.rpow_zero,mul_one,integral_const_mul] using h t ht)
  intro t
  have h₀ : ‖Lp.negPart (u t)‖^2 = 0 := by
    have hu := he t.val t.prop
    exact (by simpa only [E,clampTimeInterval_apply_of_mem hT t.prop,Subtype.eta] using hu)
  have hz : Lp.negPart (u t) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h₀)
  filter_upwards [Lp.coeFn_negPart_eq_max (u t),Lp.coeFn_zero ℝ 2 μ] with x hx hzero
  rw [hz,hzero] at hx
  exact neg_nonpos.mp ((le_max_left (-(u t x)) 0).trans_eq hx.symm)

end DufetelleMath.Analysis
