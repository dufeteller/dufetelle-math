/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exponential moment obstruction to a bounded calibration denominator

The probabilistic reduction to the moment inequalities is described
in docs/MOMENT_OBSTRUCTION.md. The argument here is measure theoretic.
-/

open MeasureTheory Real
set_option autoImplicit false
namespace LSV.Calibration.Comparison.MomentObstruction

theorem rate_order {c A B : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → c * exp (t*A) ≤ exp (t*B)) :
    A ≤ B := by
  by_contra! hlt
  let t := 1/(c*(A-B))
  have ht : 0 < t := div_pos one_pos (mul_pos hc (sub_pos.mpr hlt))
  have hh := h t ht
  rw [show t*A = t*(A-B)+t*B by ring, exp_add, ← mul_assoc] at hh
  have he := le_of_mul_le_mul_right (show c * exp (t*(A-B)) * exp (t*B) ≤
    1 * exp (t*B) by simpa using hh) (exp_pos _)
  have hi : c*(t*(A-B)) = 1 := by
    unfold t
    have hu := sub_pos.mpr hlt
    field_simp
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (t*(A-B))) hc.le]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Comparison of all positive exponential moments with a deterministic
envelope forces an almost sure bound, including on very rare events. -/
theorem ae_budget {V : Ω → ℝ} {B : ℝ} (hv : Measurable V)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun x => exp (t*V x)) μ)
    (hb : ∀ t : ℝ, 0 < t → (∫ x, exp (t*V x) ∂μ) ≤ exp (t*B)) :
    ∀ᵐ x ∂μ, V x ≤ B := by
  have h : ∀ q : ℚ, ∀ᵐ x ∂μ, B < (q:ℝ) → V x < (q:ℝ) := by
    intro q
    by_cases hq : B < (q:ℝ)
    · let S := {x | (q:ℝ) ≤ V x}
      have hs : MeasurableSet S := measurableSet_le measurable_const hv
      have hz : μ S = 0 := by
        by_contra hn
        have hp : 0 < μ.real S := ENNReal.toReal_pos hn (measure_ne_top μ S)
        apply hq.not_ge
        apply rate_order hp
        intro t ht
        have hl := setIntegral_mono_on (integrable_const (μ := μ) (exp (t*q))).integrableOn
          (hi t ht).integrableOn hs (fun x hx =>
            exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht.le))
        rw [setIntegral_const, smul_eq_mul] at hl
        exact hl.trans ((setIntegral_le_integral (hi t ht)
          (ae_of_all _ fun _ => (exp_pos _).le)).trans (hb t ht))
      have he : ∀ᵐ x ∂μ, V x < (q:ℝ) := by
        rw [ae_iff]
        simpa only [not_lt] using hz
      exact he.mono (fun _ hx _ => hx)
    · exact ae_of_all _ fun _ hh => (hq hh).elim
  filter_upwards [ae_all_iff.mpr h] with x hx
  by_contra! hn
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hn
  exact hq'.not_ge (hx q hq).le

/-- A common upper bound on the denominator would cap the integrated
factor. The input compares discounted price moments with target moments. -/
theorem integrated_factor_cap {Y : Ω → ℝ} {a M B : ℝ} (ha : 0 < a) (hm : 0 < M)
    (hy : Measurable Y) (price : ℝ → ℝ)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun x => exp (t*(a/M*Y x))) μ)
    (hl : ∀ t : ℝ, 0 < t → (∫ x, exp (t*(a/M*Y x)) ∂μ) ≤ price t)
    (hu : ∀ t : ℝ, 0 < t → price t ≤ exp (t*B)) :
    ∀ᵐ x ∂μ, Y x ≤ B*M/a := by
  have h := ae_budget (measurable_const.mul hy) hi (fun t ht =>
    (hl t ht).trans (hu t ht))
  filter_upwards [h] with x hx
  change a/M*Y x ≤ B at hx
  rw [div_mul_eq_mul_div, div_le_iff₀ hm] at hx
  rw [le_div_iff₀ ha, mul_comm]
  exact hx

/-- A tail bound under the mean tilt forces a bound on the raw mean.
Here A is the ordinary first moment below R and H the tilted upper mass. -/
theorem cap_from_tilt {M A R H : ℝ} (hm : 0 < M) (ha : A ≤ R)
    (he : A = M*(1-H)) (hh : H ≤ 1/2) : M ≤ 2*R := by
  nlinarith

end LSV.Calibration.Comparison.MomentObstruction
