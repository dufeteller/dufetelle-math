/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.LocalBallMaximal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Spatial increments of a primitive controlled by its maximal sectional
energy at an endpoint. -/

open MeasureTheory Set Metric
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LSV

/-- The maximal average of the `p`-th power of the derivative controls
a spatial increment divided by its length. The radius bound need only
cover twice the distance between the endpoints. -/
theorem primitive_abs_increment_le_maximal_root {p R x y : ℝ} (hp : 1 < p)
    (hR : 2 * |x - y| ≤ R) (D f : ℝ → ℝ) (hD : Measurable D)
    (hi : IntervalIntegrable D volume x y) (hf : f y - f x = ∫ s in x..y, D s) :
    ENNReal.ofReal |f y - f x| ≤ ENNReal.ofReal (4 * |x - y|) *
      localBallMaximal R (fun z => ENNReal.ofReal |D z| ^ p) x ^ (1 / p) := by
  by_cases hxy : x = y
  · simp [hxy]
  have hdist : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨r, hr₀, hr₁⟩ := exists_rat_btwn (show |x - y| < 2 * |x - y| by linarith)
  have hr : 0 < (r : ℝ) := hdist.trans hr₀
  let ν := (volume : Measure ℝ).restrict (ball x (r : ℝ))
  let L := volume (ball x (r : ℝ))
  let F := fun z => ENNReal.ofReal |D z|
  let M := localBallMaximal R (fun z => F z ^ p) x
  have hball : uIoc x y ⊆ ball x (r : ℝ) := by
    intro z hz
    have hz' := uIoc_subset_uIcc hz
    rw [mem_ball, Real.dist_eq]
    exact (show |z - x| ≤ |x - y| by
      rcases le_total x y with hxy | hyx
      · rw [uIcc_of_le hxy] at hz'
        rw [abs_of_nonneg (sub_nonneg.mpr hz'.1), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
        linarith only [hz'.2]
      · rw [uIcc_of_ge hyx] at hz'
        rw [abs_of_nonpos (sub_nonpos.mpr hz'.2), neg_sub, abs_of_nonneg (sub_nonneg.mpr hyx)]
        linarith only [hz'.1]).trans_lt hr₀
  have hL₀ : L ≠ 0 := by
    rw [show L = ENNReal.ofReal (2 * (r : ℝ)) from Real.volume_ball x r]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hLfin : L ≠ ∞ := by
    rw [show L = ENNReal.ofReal (2 * (r : ℝ)) from Real.volume_ball x r]
    exact ENNReal.ofReal_ne_top
  have hM : L⁻¹ * (∫⁻ z, F z ^ p ∂ν) ≤ M := by
    have h := le_iSup (fun q : ℚ => if 0 < (q : ℝ) ∧ (q : ℝ) ≤ R then
      (volume (ball x (q : ℝ)))⁻¹ * ∫⁻ z in ball x (q : ℝ), F z ^ p else 0) r
    have hrR : 0 < (r : ℝ) ∧ (r : ℝ) ≤ R := ⟨hr, hr₁.le.trans hR⟩
    simpa only [M, L, ν, localBallMaximal, ite_eq_left hrR] using h
  have hMF : (∫⁻ z, F z ^ p ∂ν) ≤ L * M := by
    have h₁ : L * (L⁻¹ * ∫⁻ z, F z ^ p ∂ν) ≤ L * M := by gcongr
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hL₀ hLfin, one_mul] at h₁
  have hconj := Real.HolderConjugate.conjExponent hp
  have hFm : Measurable F := (continuous_abs.measurable.comp hD).ennreal_ofReal
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hFm.aemeasurable
    (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) ν)
  have hreal : ENNReal.ofReal |f y - f x| ≤ ∫⁻ z in uIoc x y, F z := by
    rw [hf, intervalIntegral.abs_intervalIntegral_eq, ← ofReal_integral_eq_lintegral_ofReal hi.def'.abs
      (ae_of_all _ (fun z => abs_nonneg (D z)))]
    exact ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
  calc
    _ ≤ ∫⁻ z in uIoc x y, F z := hreal
    _ ≤ ∫⁻ z, F z ∂ν := lintegral_mono_set hball
    _ ≤ (∫⁻ z, F z ^ p ∂ν) ^ (1 / p) * L ^ (1 / Real.conjExponent p) := by
      simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, ν, Measure.restrict_apply_univ, L] using hHolder
    _ ≤ (L * M) ^ (1 / p) * L ^ (1 / Real.conjExponent p) := by
      exact mul_le_mul_left (ENNReal.rpow_le_rpow hMF hconj.one_div_nonneg) _
    _ = L * M ^ (1 / p) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hconj.one_div_nonneg, mul_right_comm,
        ← ENNReal.rpow_add _ _ hL₀ hLfin,
        show 1 / p + 1 / Real.conjExponent p = 1 from by simpa [one_div] using hconj.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    _ ≤ _ := by
      gcongr
      rw [show L = ENNReal.ofReal (2 * (r : ℝ)) from Real.volume_ball x r]
      exact ENNReal.ofReal_le_ofReal (by linarith)

end LSV
