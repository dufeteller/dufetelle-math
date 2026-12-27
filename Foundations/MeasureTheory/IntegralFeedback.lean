/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A short interval estimate for fourth moments with a linear feedback term. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- Only the uniform bound and the integral identity are needed. No
differentiability of the moment or continuity of the integrand is required. -/
theorem integral_feedback_bound {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (S g : ℝ → ℝ) (hb : BddAbove (S '' Icc 0 h)) (h₀ : 0 ≤ S 0)
    (hg : IntegrableOn g (Ioc 0 h)) (he : ∀ t ∈ Icc 0 h, S t - S 0 = ∫ u in Ioc 0 t, g u)
    (hu : ∀ u ∈ Ioc 0 h, g u ≤ S u / (2*h) + c*h) :
    S h ≤ 2*(S 0 + c*h^2) := by
  let m := sSup (S '' Icc 0 h)
  have hm (t : ℝ) (ht : t ∈ Icc 0 h) : S t ≤ m := le_csSup hb (mem_image_of_mem S ht)
  have hm₀ := h₀.trans (hm 0 (left_mem_Icc.mpr hh.le))
  let D := m/(2*h) + c*h
  have hd : 0 ≤ D := by unfold D; positivity
  have H (t : ℝ) (ht : t ∈ Icc 0 h) : S t ≤ S 0 + (m/2+c*h^2) := by
    have H₁ : ∀ u ∈ Ioc 0 t, g u ≤ D := by
      intro u hu'
      have hi := Ioc_subset_Ioc_right ht.2 hu'
      exact (hu u hi).trans (add_le_add_left
        (div_le_div_of_nonneg_right (hm u (Ioc_subset_Icc_self hi)) (by positivity)) _)
    have H₂ := setIntegral_mono_on (hg.mono_set (Ioc_subset_Ioc_right ht.2))
      (integrableOn_const (measure_Ioc_lt_top (a := 0) (b := t)).ne (C := D))
      measurableSet_Ioc H₁
    rw [setIntegral_const,Real.volume_real_Ioc_of_le ht.1,sub_zero,smul_eq_mul] at H₂
    have H₃ : S t - S 0 ≤ m/2+c*h^2 := by
      rw [he t ht]
      refine H₂.trans ((mul_le_mul_of_nonneg_right ht.2 hd).trans_eq ?_)
      unfold D
      field_simp
    linarith
  have Hm : m ≤ S 0 + (m/2+c*h^2) :=
    csSup_le ⟨S 0,mem_image_of_mem S (left_mem_Icc.mpr hh.le)⟩
      (by rintro _ ⟨t,ht,rfl⟩; exact H t ht)
  exact (hm h (right_mem_Icc.mpr hh.le)).trans (by linarith)

end DufetelleMath.MeasureTheory
