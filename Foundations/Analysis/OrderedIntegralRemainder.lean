/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! Ordered double integrals and quadratic local remainders. -/

open Set MeasureTheory intervalIntegral
open scoped Topology

namespace DufetelleMath.Analysis

/-- A uniform norm bound on the integrand of an ordered double time integral
gives the exact area factor `T²/2`. -/
theorem norm_ordered_double_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T M : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ → E)
    (hf : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 t, ‖f t u‖ ≤ M) :
    ‖∫ t in 0..T, (∫ u in 0..t, f t u)‖ ≤ M * T^2 / 2 := by
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) : ‖∫ u in 0..t, f t u‖ ≤ M*t := by
    have hinterval (u : ℝ) (hu : u ∈ uIoc 0 t) : ‖f t u‖ ≤ M := by
      rw [uIoc_of_le ht.1] at hu
      exact hf t ht u (Ioc_subset_Icc_self hu)
    simpa only [sub_zero, abs_of_nonneg ht.1] using norm_integral_le_of_norm_le_const hinterval
  have hcont : IntervalIntegrable (fun t : ℝ => M*t) volume 0 T :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  calc
    _ ≤ ∫ t in 0..T, M*t :=
      norm_integral_le_of_norm_le hT
        (ae_of_all _ fun t ht => hi t (Ioc_subset_Icc_self ht)) hcont
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- A quadratic local remainder certifies the proposed linear differential. -/
theorem hasFDerivAt_of_quadratic_remainder
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : D → E) (L : D →L[ℝ] E) (x : D) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ e in 𝓝 (0 : D), ‖f (x + e) - f x - L e‖ ≤ C * ‖e‖^2) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hC' : 0 < C + 1 := by positivity
  filter_upwards [h, Metric.ball_mem_nhds (0 : D) (div_pos hε hC')] with e he hb
  have hn := (lt_div_iff₀ hC').mp (mem_ball_zero_iff.mp hb)
  have hsmall : C * ‖e‖ ≤ ε := by
    linarith only [hn, norm_nonneg e]
  calc
    _ ≤ C * ‖e‖^2 := he
    _ = (C * ‖e‖) * ‖e‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg e)

end DufetelleMath.Analysis
