/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! The integrable singular weight for the market Hilbert pivot. -/

open MeasureTheory Set Function
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

private theorem lintegral_rpow_Ioi {p z : ℝ} (hp : p < -1) (hz : 0 < z) :
    (∫⁻ t in Ioi z, ENNReal.ofReal (t^p)) =
      ENNReal.ofReal (-1/(p+1))*ENNReal.ofReal (z^(p+1)) := by
  have hI := integrableOn_Ioi_rpow_of_lt hp hz
  have hNN : ∀ᵐ t ∂volume.restrict (Ioi z), 0 ≤ t^p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hz.trans ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hI hNN,integral_Ioi_rpow_of_lt hp hz,
    ← ENNReal.ofReal_mul (div_nonneg_of_nonpos (by norm_num) (by linarith only [hp]))]
  congr 1
  ring

/-- Tonelli replaces the outer rpow kernel of a positive causal integral
by its explicit tail primitive on the same positive interval. -/
theorem weighted_causal_integral_le (g : ℝ → ℝ≥0∞) (hg : Measurable g) (a : ℝ)
    {p : ℝ} (hp : p < -1) :
    (∫⁻ t in Ioo 0 a, ENNReal.ofReal (t^p)*(∫⁻ z in Ioo 0 t, g z)) ≤
      ENNReal.ofReal (-1/(p+1))*(∫⁻ z in Ioo 0 a, ENNReal.ofReal (z^(p+1))*g z) := by
  let μ := volume.restrict (Ioo 0 a)
  let w := fun t : ℝ => ENNReal.ofReal (t^p)
  have hw : Measurable w := (measurable_id.pow_const _).ennreal_ofReal
  let h := fun t z : ℝ => if z < t then w t*g z else 0
  have hMeas : Measurable (uncurry h) := by
    change Measurable (fun p : ℝ × ℝ => if p.2 < p.1 then w p.1*g p.2 else 0)
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hw.comp measurable_fst).mul (hg.comp measurable_snd)) measurable_const
  have hInner (t : ℝ) (ht : t ∈ Ioo 0 a) :
      w t*(∫⁻ z in Ioo 0 t, g z) = ∫⁻ z, h t z ∂μ := by
    have he : Iio t ∩ Ioo (0:ℝ) a = Ioo 0 t := by
      ext z
      simp only [mem_inter_iff,mem_Iio,mem_Ioo]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
    have hi : h t = (Iio t).indicator (fun z => w t*g z) := by
      funext z
      simp only [h,Set.indicator,mem_Iio]
    rw [hi,lintegral_indicator measurableSet_Iio,show μ.restrict (Iio t) = volume.restrict (Ioo 0 t) by
      rw [Measure.restrict_restrict measurableSet_Iio,he],
      lintegral_const_mul _ hg]
  have hRight (z : ℝ) (hz : z ∈ Ioo 0 a) :
      (∫⁻ t, h t z ∂μ) ≤ ENNReal.ofReal (-1/(p+1))*(ENNReal.ofReal (z^(p+1))*g z) := by
    have hi : (fun t => h t z) = (Ioi z).indicator (fun t => w t*g z) := by
      funext t
      simp only [h,Set.indicator,mem_Ioi]
    rw [hi,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
    refine (lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl).trans_eq ?_
    rw [lintegral_mul_const _ hw,lintegral_rpow_Ioi hp hz.1,mul_assoc]
  have hWa : Measurable (fun z : ℝ => ENNReal.ofReal (z^(p+1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  calc
    _ = ∫⁻ t, ∫⁻ z, h t z ∂μ ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hInner t ht
    _ = ∫⁻ z, ∫⁻ t, h t z ∂μ ∂μ := lintegral_lintegral_swap hMeas.aemeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal (-1/(p+1))*(ENNReal.ofReal (z^(p+1))*g z) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact hRight z hz
    _ = _ := lintegral_const_mul _ (hWa.mul hg)

/-- The factor two for the squared causal average in the singular market
pivot. Its kernel is (t^{-3/2}) because the averaging factor is (t^{-1})
and the price weight is (t^{-1/2}). -/
theorem weighted_causal_square_average_le (g : ℝ → ℝ≥0∞) (hg : Measurable g) (a : ℝ) :
    (∫⁻ t in Ioo 0 a, ENNReal.ofReal (t^(-3/2:ℝ))*(∫⁻ z in Ioo 0 t, g z)) ≤
      2*(∫⁻ z in Ioo 0 a, ENNReal.ofReal (z^(-1/2:ℝ))*g z) := by
  have h := weighted_causal_integral_le g hg a (p := (-3/2:ℝ)) (by norm_num)
  rw [show (-3/2:ℝ)+1 = -1/2 by norm_num, show (-1:ℝ)/(-1/2) = 2 by norm_num] at h
  simpa only [ENNReal.ofReal_ofNat] using h

private theorem lintegral_rpow_Ioo {p t : ℝ} (hp : -1 < p) (ht : 0 < t) :
    (∫⁻ z in Ioo 0 t, ENNReal.ofReal (z^p)) =
      ENNReal.ofReal ((p+1)⁻¹)*ENNReal.ofReal (t^(p+1)) := by
  have hI := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr hp
  have hNN : ∀ᵐ z ∂volume.restrict (Ioo 0 t), 0 ≤ z^p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact Real.rpow_nonneg hz.1.le _
  have hx : 0 < p+1 := by linarith only [hp]
  rw [← ofReal_integral_eq_lintegral_ofReal hI hNN,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le,integral_rpow (Or.inl hp),
    Real.zero_rpow hx.ne',sub_zero,div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]

private theorem ennreal_rpow_kernel_mul {t p q : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t^p)*ENNReal.ofReal (t^q) = ENNReal.ofReal (t^(p+q)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),Real.rpow_add ht]

/-- Cauchy–Schwarz and Tonelli give the squared Hardy norm bound (16/9)
for the reference weight (t^{-1/2}). The power (t^{-5/2}) includes
the square of the dividing factor in the Hardy average. -/
theorem weighted_hardy_sq_le (f : ℝ → ℝ≥0∞) (hf : Measurable f) (a : ℝ) :
    (∫⁻ t in Ioo 0 a, ENNReal.ofReal (t^(-5/2:ℝ))*(∫⁻ z in Ioo 0 t, f z)^2) ≤
      ENNReal.ofReal (16/9)*(∫⁻ z in Ioo 0 a, ENNReal.ofReal (z^(-1/2:ℝ))*(f z)^2) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (4/3)
  let g := fun z : ℝ => ENNReal.ofReal (z^(1/4:ℝ))*(f z)^2
  have hg : Measurable g := ((measurable_id.pow_const _).ennreal_ofReal).mul (hf.pow_const 2)
  have hcauchy (t : ℝ) (ht : 0 < t) :
      (∫⁻ z in Ioo 0 t, f z)^2 ≤ c*ENNReal.ofReal (t^(3/4:ℝ))*(∫⁻ z in Ioo 0 t, g z) := by
    let u := fun z : ℝ => ENNReal.ofReal (z^(-1/8:ℝ))
    let v := fun z : ℝ => ENNReal.ofReal (z^(1/8:ℝ))*f z
    let μ := volume.restrict (Ioo 0 t)
    have hu : Measurable u := (measurable_id.pow_const _).ennreal_ofReal
    have hv : Measurable v := ((measurable_id.pow_const _).ennreal_ofReal).mul hf
    have hHolder : Real.HolderConjugate 2 2 := ⟨by norm_num,by norm_num,by norm_num⟩
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hHolder hu.aemeasurable hv.aemeasurable
    have hUV : (∫⁻ z, u z*v z ∂μ) = ∫⁻ z, f z ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      dsimp only [u,v]
      rw [← mul_assoc,ennreal_rpow_kernel_mul hz.1,show (-1/8:ℝ)+1/8 = 0 by norm_num,
        Real.rpow_zero,ENNReal.ofReal_one,one_mul]
    have hU : (∫⁻ z, (u z)^(2:ℝ) ∂μ) = c*ENNReal.ofReal (t^(3/4:ℝ)) := by
      have hh : (∫⁻ z, (u z)^(2:ℝ) ∂μ) = ∫⁻ z, ENNReal.ofReal (z^(-1/4:ℝ)) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        dsimp only [u]
        rw [ENNReal.ofReal_rpow_of_nonneg (p := (2:ℝ)) (Real.rpow_nonneg hz.1.le _) (by norm_num),
          ← Real.rpow_mul hz.1.le,show (-1/8:ℝ)*2 = -1/4 by norm_num]
      rw [hh]
      have hI := lintegral_rpow_Ioo (p := (-1/4:ℝ)) (by norm_num) ht
      rw [show (-1/4:ℝ)+1 = 3/4 by norm_num, show ((3/4:ℝ)⁻¹) = 4/3 by norm_num] at hI
      exact hI
    have hV : (∫⁻ z, (v z)^(2:ℝ) ∂μ) = ∫⁻ z, g z ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      dsimp only [v,g]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_rpow_of_nonneg (p := (2:ℝ))
        (Real.rpow_nonneg hz.1.le _) (by norm_num),← Real.rpow_mul hz.1.le,
        show (1/8:ℝ)*2 = 1/4 by norm_num,← ENNReal.rpow_natCast (f z) 2]
      rfl
    simp only [Pi.mul_apply] at h
    rw [hUV,hU,hV] at h
    have hh := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul,← ENNReal.rpow_mul,show (1/2:ℝ)*2 = 1 by norm_num,
      ENNReal.rpow_one,ENNReal.rpow_one] at hh
    exact_mod_cast hh
  have hBound :
      (∫⁻ t in Ioo 0 a, ENNReal.ofReal (t^(-5/2:ℝ))*(∫⁻ z in Ioo 0 t, f z)^2) ≤
        ∫⁻ t in Ioo 0 a, c*(ENNReal.ofReal (t^(-7/4:ℝ))*(∫⁻ z in Ioo 0 t, g z)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    calc
      _ ≤ ENNReal.ofReal (t^(-5/2:ℝ))*(c*ENNReal.ofReal (t^(3/4:ℝ))*(∫⁻ z in Ioo 0 t, g z)) :=
        mul_le_mul_of_nonneg_left (hcauchy t ht.1) zero_le
      _ = _ := by
        have he := ennreal_rpow_kernel_mul (p := (-5/2:ℝ)) (q := (3/4:ℝ)) ht.1
        rw [show (-5/2:ℝ)+3/4 = -7/4 by norm_num] at he
        rw [← he]
        ac_rfl
  have hM : Monotone (fun t : ℝ => ∫⁻ z in Ioo 0 t, g z) := by
    intro x y hxy
    exact lintegral_mono_set (Ioo_subset_Ioo_right hxy)
  have hKernel : Measurable (fun t : ℝ => ENNReal.ofReal (t^(-7/4:ℝ))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hProd : Measurable (fun t => ENNReal.ofReal (t^(-7/4:ℝ))*(∫⁻ z in Ioo 0 t, g z)) :=
    hKernel.mul hM.measurable
  rw [lintegral_const_mul c hProd] at hBound
  have hTail := weighted_causal_integral_le g hg a (p := (-7/4:ℝ)) (by norm_num)
  rw [show (-7/4:ℝ)+1 = -3/4 by norm_num, show (-1:ℝ)/(-3/4) = 4/3 by norm_num] at hTail
  refine hBound.trans ((mul_le_mul_of_nonneg_left hTail zero_le).trans_eq ?_)
  rw [← mul_assoc]
  have hc : c*ENNReal.ofReal (4/3) = ENNReal.ofReal (16/9) := by
    dsimp only [c]
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4/3)]
    congr 1
    norm_num
  rw [hc]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  dsimp only [g]
  rw [← mul_assoc,ennreal_rpow_kernel_mul hz.1,show (-3/4:ℝ)+1/4 = -1/2 by norm_num]

end DufetelleMath.Analysis
