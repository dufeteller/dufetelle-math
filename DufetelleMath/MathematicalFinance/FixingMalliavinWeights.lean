/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Deterministic estimates and triangular inversion for the cellwise
independent-noise Malliavin weights. -/

open MeasureTheory Set Finset
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Integrated conditional covariance on one cell, written using the flow
Jacobian (J), the variance multiplier (a), and the factor variance (V). -/
noncomputable def fixingCellMalliavinVariance
    (J ρ a V : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ u in s..t, (1-(ρ u)^2)*a u*V u/(J u)^2

/-- The diagonal covariance of a cell admits a strictly positive lower
bound in terms of its integrated variance, and its inverse has the exact
factor appearing in the smoothing estimate. -/
theorem fixingCellMalliavinVariance_reciprocal_le
    (J ρ a V : ℝ → ℝ) {s t ρ₀ a₀ M : ℝ}
    (hst : s ≤ t) (hρ₀ : ρ₀ < 1) (ha₀ : 0 < a₀)
    (hJ : ∀ u ∈ Icc s t, 0 < J u ∧ J u ≤ M) (hM : 0 < M)
    (hρ : ∀ u ∈ Icc s t, |ρ u| ≤ ρ₀)
    (ha : ∀ u ∈ Icc s t, a₀ ≤ a u) (hV : ∀ u ∈ Icc s t, 0 ≤ V u)
    (hVI : IntervalIntegrable V volume s t) (hPos : 0 < ∫ u in s..t, V u)
    (hI : IntervalIntegrable (fun u => (1-(ρ u)^2)*a u*V u/(J u)^2) volume s t) :
    0 < fixingCellMalliavinVariance J ρ a V s t ∧
      (fixingCellMalliavinVariance J ρ a V s t)⁻¹ ≤
        M^2/((1-ρ₀^2)*a₀*(∫ u in s..t, V u)) := by
  let c := (1-ρ₀^2)*a₀/M^2
  have htI : t ∈ Icc s t := ⟨hst,le_rfl⟩
  have hρ₀₀ : 0 ≤ ρ₀ := (abs_nonneg _).trans (hρ t htI)
  have hcρ : 0 < 1-ρ₀^2 := sub_pos.mpr
    (by simpa only [one_pow] using pow_lt_pow_left₀ hρ₀ hρ₀₀ (by norm_num : (2:ℕ) ≠ 0))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hInt : (∫ u in s..t, c*V u) ≤ fixingCellMalliavinVariance J ρ a V s t := by
    apply intervalIntegral.integral_mono_on hst (hVI.const_mul c) hI
    intro u hu
    have hρsq : (ρ u)^2 ≤ ρ₀^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hρ u hu) 2
    have hm := mul_le_mul (sub_le_sub_left hρsq 1) (ha u hu) ha₀.le
      (hcρ.le.trans (sub_le_sub_left hρsq 1))
    have hj := pow_le_pow_left₀ (hJ u hu).1.le (hJ u hu).2 2
    dsimp only [c]
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg
      (mul_nonneg (hcρ.le.trans (sub_le_sub_left hρsq 1)) (ha₀.le.trans (ha u hu))) (hV u hu))
      (mul_le_mul_of_nonneg_right hm (hV u hu)) (sq_pos_of_pos (hJ u hu).1) hj
  rw [intervalIntegral.integral_const_mul] at hInt
  refine ⟨(mul_pos hc hPos).trans_le hInt,?_⟩
  refine (inv_anti₀ (mul_pos hc hPos) hInt).trans_eq ?_
  dsimp only [c]
  field_simp [hcρ.ne',ha₀.ne',hPos.ne',hM.ne']

/-- The normalized adapted weights undo the lower-triangular fixing
Jacobian by successive differences. Index zero is the initial point. -/
theorem fixingMalliavinWeights_telescope (U J L : ℕ → ℝ) (h₀ : U 0 = 0)
    (hJ : ∀ n, J n ≠ 0) (hL : ∀ n, L n ≠ 0) (i : ℕ) :
    J i * (∑ j ∈ range i, ((U (j+1)/J (j+1)-U j/J j)/L j)*L j) = U i := by
  have h (j : ℕ) : ((U (j+1)/J (j+1)-U j/J j)/L j)*L j = U (j+1)/J (j+1)-U j/J j :=
    div_mul_cancel₀ _ (hL j)
  simp_rw [h]
  rw [sum_range_sub (fun n => U n/J n),h₀,zero_div,sub_zero,mul_comm,div_mul_cancel₀ _ (hJ i)]

end DufetelleMath.MathematicalFinance
