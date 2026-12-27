/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Prod
import Foundations.MeasureTheory.MixedDensityConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open MeasureTheory Filter

namespace LSV.FluxEstimates

theorem one_sub_sqrt_inv_one_add_le_min (u : ℝ) (hu : 0 ≤ u) :
    1 - Real.sqrt ((1 + u)⁻¹) ≤ min 1 (u / 2) := by
  let w := Real.sqrt ((1 + u)⁻¹)
  have hd : 0 < 1 + u := by linarith
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hwn : w ^ 2 = (1 + u)⁻¹ := Real.sq_sqrt (by positivity)
  have hw1 : w ≤ 1 := by
    change Real.sqrt ((1 + u)⁻¹) ≤ 1
    calc
      Real.sqrt ((1 + u)⁻¹) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (inv_le_one_of_one_le₀ (by linarith))
      _ = 1 := Real.sqrt_one
  have heq : w ^ 2 * (1 + u) = 1 := by
    rw [hwn, inv_mul_cancel₀ hd.ne']
  have hfactor : (1 - w) * (1 + w) = u * w ^ 2 := by nlinarith only [heq]
  have hw2 : 2 * w ^ 2 ≤ 1 + w := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw1) (show 0 ≤ 1 + 2 * w by linarith)]
  have hcomp := mul_le_mul_of_nonneg_left hw2 hu
  change 1 - w ≤ min 1 (u / 2)
  refine le_min (by linarith) ?_
  apply (le_of_mul_le_mul_right ?_ (show 0 < 1 + w by linarith))
  calc
    (1 - w) * (1 + w) = u * w ^ 2 := hfactor
    _ ≤ (u / 2) * (1 + w) := by linarith only [hcomp]

theorem one_sub_sqrt_inv_one_add_le_rpow (u s : ℝ) (hu : 0 ≤ u)
    (hs : 0 < s) (hs1 : s ≤ 1) :
    1 - Real.sqrt ((1 + u)⁻¹) ≤ (u / 2) ^ s := by
  refine (one_sub_sqrt_inv_one_add_le_min u hu).trans ?_
  have hu2 : 0 ≤ u / 2 := by positivity
  rcases eq_or_lt_of_le hu2 with hz | hp
  · simp [← hz, Real.zero_rpow hs.ne']
  · by_cases h : u / 2 ≤ 1
    · rw [min_eq_right h, ← Real.rpow_one (u / 2)]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp h hs1
    · rw [min_eq_left (le_of_not_ge h)]
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_ge h) hs.le

section Product
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- A fixed-density mixed flux loses only the conditional attenuation factor.
Both unattenuated factors have the same fibre mass. -/
theorem mixed_flux_attenuation_L1
    (F p : X × Y → ℝ) (q M : X → ℝ) (ε s : ℝ)
    (hF : Integrable F (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hF0 : ∀ z, 0 ≤ F z) (hp0 : ∀ z, 0 ≤ p z)
    (hM : Measurable M) (hM0 : ∀ x, 0 < M x)
    (hFq : ∀ᵐ x ∂μ, ∫ y, F (x, y) ∂ν = q x)
    (hpq : ∀ᵐ x ∂μ, ∫ y, p (x, y) ∂ν = q x)
    (hε : 0 ≤ ε) (hs : 0 < s) (hs1 : s ≤ 1)
    (hB : Integrable (fun x => q x * M x ^ (-s)) μ) :
    (∫ z, |Real.sqrt (F z * p z) -
      Real.sqrt ((F z * (M z.1 / (M z.1 + ε))) * p z)| ∂μ.prod ν)
      ≤ (ε / 2) ^ s * ∫ x, q x * M x ^ (-s) ∂μ := by
  let H := fun z => Real.sqrt (F z * p z)
  let a := fun x => 1 - Real.sqrt ((1 + ε / M x)⁻¹)
  have hH : Integrable H (μ.prod ν) := by
    simpa only [H, Real.sqrt_mul (hF0 _), Pi.mul_def] using
      (LSV.sqrt_memLp_two F hF (ae_of_all _ hF0)).integrable_mul
        (LSV.sqrt_memLp_two p hp (ae_of_all _ hp0))
  have ha : Measurable a :=
    measurable_const.sub (Real.continuous_sqrt.measurable.comp
      (measurable_const.add (measurable_const.div hM)).inv)
  have ha0 (x : X) : 0 ≤ a x := by
    apply sub_nonneg.mpr
    calc
      _ ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (inv_le_one_of_one_le₀ (by
          linarith [div_nonneg hε (hM0 x).le]))
      _ = 1 := Real.sqrt_one
  have ha1 (x : X) : a x ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  have hHa : Integrable (fun z => H z * a z.1) (μ.prod ν) := by
    apply hH.mono' (hH.aestronglyMeasurable.mul (ha.comp measurable_fst).aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      change ‖H z * a z.1‖ ≤ H z
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (ha0 _))]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha1 z.1) (Real.sqrt_nonneg (F z * p z))
  have hpoint (z : X × Y) :
      |Real.sqrt (F z * p z) -
       Real.sqrt ((F z * (M z.1 / (M z.1 + ε))) * p z)| = H z * a z.1 := by
    have hm := hM0 z.1
    have hden : 0 < M z.1 + ε := by linarith
    have hpos : 0 < 1 + ε / M z.1 := by positivity
    have hfrac : M z.1 / (M z.1 + ε) = (1 + ε / M z.1)⁻¹ := by
      field_simp [hm.ne', hden.ne', hpos.ne']
    rw [show (F z * (M z.1 / (M z.1 + ε))) * p z =
      (F z * p z) * (M z.1 / (M z.1 + ε)) by ring,
      Real.sqrt_mul (mul_nonneg (hF0 z) (hp0 z)), ← mul_one_sub, hfrac]
    exact abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (ha0 z.1))
  simp_rw [hpoint]
  rw [integral_prod _ hHa]
  rw [← integral_const_mul]
  apply integral_mono_ae hHa.integral_prod_left (hB.const_mul _)
  filter_upwards [hH.prod_right_ae, hF.prod_right_ae, hp.prod_right_ae, hFq, hpq] with x hHx hFx hpx hfx hpxq
  rw [integral_mul_const]
  have hHq : (∫ y, H (x, y) ∂ν) ≤ q x := by
    calc
      _ ≤ ∫ y, (F (x, y) + p (x, y)) / 2 ∂ν := by
        apply integral_mono hHx ((hFx.add hpx).div_const 2)
        intro y
        change Real.sqrt (F (x, y) * p (x, y)) ≤ (F (x, y) + p (x, y)) / 2
        rw [Real.sqrt_mul (hF0 (x, y))]
        nlinarith only [sq_nonneg (Real.sqrt (F (x, y)) - Real.sqrt (p (x, y))),
          Real.sq_sqrt (hF0 (x, y)), Real.sq_sqrt (hp0 (x, y))]
      _ = q x := by rw [integral_div, integral_add hFx hpx, hfx, hpxq]; ring
  have hq0 : 0 ≤ q x := hpxq ▸ integral_nonneg (fun y => hp0 (x, y))
  have hab := one_sub_sqrt_inv_one_add_le_rpow (ε / M x) s
    (div_nonneg hε (hM0 x).le) hs hs1
  calc
    _ ≤ q x * a x := mul_le_mul_of_nonneg_right hHq (ha0 x)
    _ ≤ q x * ((ε / M x) / 2) ^ s := mul_le_mul_of_nonneg_left hab hq0
    _ = _ := by
      rw [show (ε / M x) / 2 = (ε / 2) / M x by ring,
        Real.div_rpow (div_nonneg hε (by norm_num)) (hM0 x).le,
        Real.rpow_neg (hM0 x).le, div_eq_mul_inv]
      ring

end Product

end LSV.FluxEstimates
