/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace LSV.FluxEstimates

theorem flux_reg_nonneg (f m e : ℝ) (hf : 0 ≤ f) (hm : 0 < m) (he : 0 < e) :
    0 ≤ f/(m+e) := div_nonneg hf (by positivity)

theorem flux_reg_le (f m e : ℝ) (hf : 0 ≤ f) (hm : 0 < m) (he : 0 < e) :
    f/(m+e) ≤ f/m := by
  apply (div_le_div_iff₀ (by positivity : 0 < m+e) hm).2
  nlinarith [mul_nonneg hf he.le]

theorem flux_reg_diff (f m e : ℝ) (hm : 0 < m) (he : 0 < e) :
    f/m-f/(m+e) = (f/m)*(e/(m+e)) := by
  have h : m+e ≠ 0 := by positivity
  field_simp [hm.ne', h] <;> ring

theorem defect_ratio (m e : ℝ) (hm : 0 < m) (he : 0 < e) :
    e/(m+e) = (e/m)/(1+e/m) := by
  have h : m+e ≠ 0 := by positivity
  have h' : 1+e/m ≠ 0 := by positivity
  field_simp [hm.ne', h, h'] <;> ring

theorem defect_ratio_le_min (u : ℝ) (hu : 0 ≤ u) :
    u/(1+u) ≤ min 1 u := by
  apply le_min
  · apply (div_le_iff₀ (by positivity : 0 < 1+u)).2
    linarith
  · apply (div_le_iff₀ (by positivity : 0 < 1+u)).2
    nlinarith [sq_nonneg u]

theorem exponent_complement (β : ℝ) (hβ : 0 < β) :
    1-β/(1+β) = 1/(1+β) := by
  have h : 1+β ≠ 0 := by positivity
  field_simp [h] <;> ring

theorem exponent_positive (β : ℝ) (hβ : 0 < β) :
    0 < β/(1+β) ∧ β/(1+β) < 1 := by
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 1+β)).2
    linarith

end LSV.FluxEstimates
