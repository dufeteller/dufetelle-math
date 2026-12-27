/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Passing a localized slope estimate from log-prices to prices. -/

set_option autoImplicit false

namespace LSV

/-- The inverse logarithm has Lipschitz bound `exp R` on prices whose
logarithms are at least `-R`. -/
theorem log_price_distance_le_price_distance (R x y : ℝ)
    (hx : -R ≤ x) (hy : -R ≤ y) :
    |x - y| ≤ Real.exp R * |Real.exp x - Real.exp y| := by
  have oneSide (u v : ℝ) (hu : -R ≤ u) (huv : u ≤ v) :
      v - u ≤ Real.exp R * (Real.exp v - Real.exp u) := by
    have hl := Real.add_one_le_exp (v - u)
    have he : Real.exp u * Real.exp (v - u) = Real.exp v := by rw [← Real.exp_add]; ring_nf
    have h₁ : Real.exp u * (v - u) ≤ Real.exp v - Real.exp u := by
      have hh := mul_le_mul_of_nonneg_left hl (Real.exp_pos u).le
      rw [he] at hh
      linarith
    have h₂ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (sub_nonneg.mpr huv)
    have h₃ := mul_le_mul_of_nonneg_left (h₂.trans h₁) (Real.exp_pos R).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h₃
    exact h₃
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h),
      abs_sub_comm (Real.exp x) (Real.exp y), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact oneSide x y hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact oneSide y x hy h

/-- Combining the pointwise slope and amplitude estimates gives the squared
coefficient bound in the price scale, as in (15.11). -/
theorem squared_diffusion_difference_price_budget
    (R x y L A G d : ℝ) (hx : -R ≤ x) (hy : -R ≤ y)
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hd : 0 ≤ d)
    (hs : d ≤ L * |x - y| * G) (ha : d ≤ L * A) :
    d^2 ≤ L^2 * Real.exp R * |Real.exp x - Real.exp y| * (A * G) := by
  have hprice := log_price_distance_le_price_distance R x y hx hy
  have hs' := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprice hL) hG)
  calc
    d^2 = d * d := sq d
    _ ≤ (L * (Real.exp R * |Real.exp x - Real.exp y|) * G) * (L * A) :=
      mul_le_mul hs' ha hd (by positivity)
    _ = _ := by ring

/-- The complementary factor-first correlation is Lipschitz on the
original uniformly nondegenerate correlation range. -/
theorem correlation_complement_abs_sub_le (r s ρ : ℝ) (hρ : ρ < 1)
    (hr : |r| ≤ ρ) (hs : |s| ≤ ρ) :
    |Real.sqrt (1 - r^2) - Real.sqrt (1 - s^2)| ≤
      (ρ / Real.sqrt (1 - ρ^2)) * |r - s| := by
  have hρ₀ := (abs_nonneg r).trans hr
  have hρ₂ : 0 < 1 - ρ^2 := by nlinarith only [mul_pos (sub_pos.mpr hρ) (by linarith : 0 < 1 + ρ)]
  have hr₂ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hs₂ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hr₂ hs₂
  let u := Real.sqrt (1 - r^2)
  let v := Real.sqrt (1 - s^2)
  let c := Real.sqrt (1 - ρ^2)
  have hc : 0 < c := Real.sqrt_pos.mpr hρ₂
  have hu : c ≤ u := Real.sqrt_le_sqrt (sub_le_sub_left hr₂ _)
  have hv : c ≤ v := Real.sqrt_le_sqrt (sub_le_sub_left hs₂ _)
  have hsum : 0 ≤ u + v := (by positivity : 0 ≤ 2 * c).trans (by linarith only [hu, hv])
  have hu₂ : u^2 = 1 - r^2 := Real.sq_sqrt (by linarith only [hr₂, hρ₂])
  have hv₂ : v^2 = 1 - s^2 := Real.sq_sqrt (by linarith only [hs₂, hρ₂])
  have hprod : (u - v) * (u + v) = (s - r) * (s + r) := by
    nlinarith only [hu₂, hv₂]
  have hbound : |u - v| * (2 * c) ≤ (2 * ρ) * |r - s| := calc
    _ ≤ |u - v| * (u + v) := mul_le_mul_of_nonneg_left (by linarith only [hu, hv]) (abs_nonneg _)
    _ = |(u - v) * (u + v)| := by rw [abs_mul, abs_of_nonneg hsum]
    _ = |r - s| * |s + r| := by rw [hprod, abs_mul, abs_sub_comm s r]
    _ ≤ |r - s| * (2 * ρ) := mul_le_mul_of_nonneg_left
      ((abs_add_le s r).trans (by linarith only [hr, hs])) (abs_nonneg _)
    _ = _ := mul_comm _ _
  change |u - v| ≤ (ρ / c) * |r - s|
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith only [hbound]

/-- A locally bounded Lipschitz prefactor times the inverse-root moment
satisfies (15.11) at two log-prices. The input `H` is the maximal bound
for the slope of that moment. -/
theorem squared_price_diffusion_gap_of_prefactor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R x y C L A H : ℝ) (Kx Ky : E) (Fx Fy : ℝ)
    (hx : -R ≤ x) (hy : -R ≤ y) (hL : 0 ≤ L) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hKx : ‖Kx‖ ≤ C) (hKy : ‖Ky‖ ≤ C) (hK : ‖Kx - Ky‖ ≤ L * |x - y|)
    (hFx : |Fx| ≤ A) (hFy : |Fy| ≤ A) (hF : |Fx - Fy| ≤ |x - y| * H) :
    ‖Fx • Kx - Fy • Ky‖^2 ≤
      (2 * C * Real.exp R) * |Real.exp x - Real.exp y| * (A * (C * H + L * A)) := by
  have hC : 0 ≤ C := (norm_nonneg Kx).trans hKx
  have hsplit : Fx • Kx - Fy • Ky = (Fx - Fy) • Kx + Fy • (Kx - Ky) := by
    rw [sub_smul, smul_sub]
    abel
  have hlocal : ‖Fx • Kx - Fy • Ky‖ ≤ |x - y| * (C * H + L * A) := calc
    _ ≤ |Fx - Fy| * ‖Kx‖ + |Fy| * ‖Kx - Ky‖ := by
      rw [hsplit]
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le ((Fx - Fy) • Kx) (Fy • (Kx - Ky))
    _ ≤ (|x - y| * H) * C + A * (L * |x - y|) :=
      add_le_add (mul_le_mul hF hKx (norm_nonneg _) (mul_nonneg (abs_nonneg _) hH))
        (mul_le_mul hFy hK (norm_nonneg _) hA)
    _ = _ := by ring
  have hamp : ‖Fx • Kx - Fy • Ky‖ ≤ 2 * C * A := calc
    _ ≤ |Fx| * ‖Kx‖ + |Fy| * ‖Ky‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_sub_le (Fx • Kx) (Fy • Ky)
    _ ≤ A * C + A * C := add_le_add (mul_le_mul hFx hKx (norm_nonneg _) hA)
      (mul_le_mul hFy hKy (norm_nonneg _) hA)
    _ = _ := by ring
  have hG : 0 ≤ C * H + L * A := by positivity
  have hlin := hlocal.trans (mul_le_mul_of_nonneg_right (log_price_distance_le_price_distance R x y hx hy) hG)
  calc
    _ = ‖Fx • Kx - Fy • Ky‖ * ‖Fx • Kx - Fy • Ky‖ := sq _
    _ ≤ (Real.exp R * |Real.exp x - Real.exp y| * (C * H + L * A)) * (2 * C * A) :=
      mul_le_mul hlin hamp (norm_nonneg _) (by positivity)
    _ = _ := by ring

end LSV
