/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Exponential Gaussian tilt and failure of bounded compensating correlation. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace DufetelleMath.MathematicalFinance

/-- The factor variance divided by its Gaussian mean. -/
noncomputable def expOUNormalizedVariance (v : ℝ≥0) (tilt y : ℝ) : ℝ :=
  Real.exp (tilt*y-tilt^2*(v:ℝ)/2)

/-- The normalized exponential tilt translates the Gaussian mean by
`tilt * v` and keeps the variance unchanged. -/
theorem expOUNormalizedVariance_mul_gaussianPDF {v : ℝ≥0} (hv : v ≠ 0) (tilt y : ℝ) :
    expOUNormalizedVariance v tilt y * gaussianPDFReal 0 v y = gaussianPDFReal (tilt*(v:ℝ)) v y := by
  have hv₀ : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [expOUNormalizedVariance,gaussianPDFReal,sub_zero]
  rw [← mul_left_comm,← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The compensating factor profile, represented as an integral up to the
current factor value. -/
noncomputable def expOUCompensatingFactor (v : ℝ≥0) (tilt y : ℝ) : ℝ :=
  (∫ z in Iic y, gaussianPDFReal 0 v z-gaussianPDFReal (tilt*(v:ℝ)) v z) / gaussianPDFReal 0 v y

/-- The same compensation is a tail integral of the normalized excess
variance, because both Gaussian densities have mass one. -/
theorem expOUCompensatingFactor_eq_tail {v : ℝ≥0} (hv : v ≠ 0) (tilt y : ℝ) :
    expOUCompensatingFactor v tilt y =
      (∫ z in Ioi y, (expOUNormalizedVariance v tilt z-1)*gaussianPDFReal 0 v z) / gaussianPDFReal 0 v y := by
  let d := fun z => gaussianPDFReal 0 v z-gaussianPDFReal (tilt*(v:ℝ)) v z
  have hd : Integrable d := (integrable_gaussianPDFReal _ _).sub (integrable_gaussianPDFReal _ _)
  have he : (∫ z, d z) = 0 := by
    rw [integral_sub (f := gaussianPDFReal 0 v) (g := gaussianPDFReal (tilt*(v:ℝ)) v)
      (integrable_gaussianPDFReal _ _) (integrable_gaussianPDFReal _ _),
      integral_gaussianPDFReal_eq_one 0 hv,integral_gaussianPDFReal_eq_one (tilt*(v:ℝ)) hv,sub_self]
  have hs := integral_add_compl (s := Iic y) measurableSet_Iic hd
  rw [compl_Iic,he] at hs
  have hTail : (∫ z in Ioi y, (expOUNormalizedVariance v tilt z-1)*gaussianPDFReal 0 v z) =
      -(∫ z in Ioi y, d z) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change (expOUNormalizedVariance v tilt z-1)*gaussianPDFReal 0 v z = -d z
      rw [sub_mul,one_mul,expOUNormalizedVariance_mul_gaussianPDF hv]
      dsimp only [d]
      ring
  rw [expOUCompensatingFactor,hTail]
  change (∫ z in Iic y, d z)/_ = _
  rw [eq_neg_of_add_eq_zero_left hs]

private theorem gaussianPDF_tail_strip_lower {v : ℝ≥0} (hv : v ≠ 0) {y z : ℝ}
    (hy : 1 ≤ y) (hz : z ∈ Icc y (y+1/y)) :
    Real.exp (-(3/(2*(v:ℝ))))*gaussianPDFReal 0 v y ≤ gaussianPDFReal 0 v z := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hv₀ : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hδ₀ : 0 ≤ z-y := sub_nonneg.mpr hz.1
  have hδ : z-y ≤ 1/y := by linarith only [hz.2]
  have hd₁ : z-y ≤ 1 := hδ.trans (div_le_one_of_le₀ hy hy₀.le)
  have hd₂ : (z-y)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hδ₀ hd₁ 2
  have hyd : (z-y)*y ≤ 1 := (le_div_iff₀ hy₀).mp hδ
  have hSq : z^2 ≤ y^2+3 := by nlinarith only [hd₂,hyd]
  have hExponent : -(3/(2*(v:ℝ)))+(-y^2/(2*(v:ℝ))) ≤ -z^2/(2*(v:ℝ)) := by
    rw [← neg_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hSq]) (by positivity)
  have hExp := Real.exp_le_exp.mpr hExponent
  simp only [gaussianPDFReal,sub_zero]
  rw [mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left hExp (by positivity)

/-- A lower bound on the Gaussian compensation obtained from a single
strip of width `1/y`. It suffices to show unbounded correlation without
requiring the exact asymptotic equivalence in Mills' formula. -/
theorem expOUCompensatingFactor_ge_tail_strip {v : ℝ≥0} (hv : v ≠ 0) {tilt y : ℝ}
    (hTilt : 0 < tilt) (hy : 1 ≤ y) (hm : 2 ≤ expOUNormalizedVariance v tilt y) :
    Real.exp (-(3/(2*(v:ℝ))))*expOUNormalizedVariance v tilt y/(2*y) ≤ expOUCompensatingFactor v tilt y := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hp₀ : 0 < gaussianPDFReal 0 v y := gaussianPDFReal_pos _ _ _ hv
  let r := fun z => (expOUNormalizedVariance v tilt z-1)*gaussianPDFReal 0 v z
  let A := Real.exp (-(3/(2*(v:ℝ))))*expOUNormalizedVariance v tilt y*gaussianPDFReal 0 v y/2
  have hr : Integrable r := by
    convert (integrable_gaussianPDFReal (tilt*(v:ℝ)) v).sub (integrable_gaussianPDFReal 0 v) using 1
    funext z
    simp only [r,Pi.sub_apply,sub_mul,one_mul,expOUNormalizedVariance_mul_gaussianPDF hv]
  have hMon (z : ℝ) (hz : y ≤ z) : expOUNormalizedVariance v tilt y ≤ expOUNormalizedVariance v tilt z := by
    exact Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left hz hTilt.le) _)
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi y)] r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact mul_nonneg (sub_nonneg.mpr (one_le_two.trans (hm.trans (hMon z hz.le)))) (gaussianPDFReal_nonneg _ _ _)
  have hStrip (z : ℝ) (hz : z ∈ Icc y (y+1/y)) : A ≤ r z := by
    have hM : expOUNormalizedVariance v tilt y/2 ≤ expOUNormalizedVariance v tilt z-1 := by
      linarith only [hm,hMon z hz.1]
    have hp := gaussianPDF_tail_strip_lower hv hy hz
    refine le_trans ?_ (mul_le_mul hM hp (by positivity) (sub_nonneg.mpr (one_le_two.trans (hm.trans (hMon z hz.1)))))
    dsimp only [A]
    apply le_of_eq
    ring
  have hStep : y ≤ y+1/y := le_add_of_nonneg_right (one_div_nonneg.mpr hy₀.le)
  have hL := intervalIntegral.integral_mono_on hStep (intervalIntegrable_const (c := A))
    (hr.intervalIntegrable (a := y) (b := y+1/y)) hStrip
  rw [intervalIntegral.integral_const,intervalIntegral.integral_of_le hStep,smul_eq_mul,add_sub_cancel_left] at hL
  have hSub : Ioc y (y+1/y) ⊆ Ioi y := fun _ hz => hz.1
  have hR := setIntegral_mono_set (hr.integrableOn (s := Ioi y)) hNonneg hSub.eventuallyLE
  rw [expOUCompensatingFactor_eq_tail hv]
  apply (le_div_iff₀ hp₀).mpr
  refine le_trans ?_ (hL.trans hR)
  dsimp only [A]
  field_simp
  exact le_rfl

/-- At the positive tail of the exponentially tilted Gaussian reference,
the compensating factor divided by the square root of the local variance
is unbounded. The lower bound grows exponentially divided by the factor. -/
theorem tendsto_expOUCompensatingFactor_ratio_atTop {v : ℝ≥0} (hv : v ≠ 0)
    {tilt : ℝ} (hTilt : 0 < tilt) :
    Tendsto (fun y => expOUCompensatingFactor v tilt y / Real.sqrt (expOUNormalizedVariance v tilt y))
      atTop atTop := by
  let C := Real.exp (-(3/(2*(v:ℝ))))*Real.exp (-(tilt^2*(v:ℝ)/4))/2
  have hC : 0 < C := by dsimp only [C]; positivity
  have hGrowth₀ : Tendsto (fun y : ℝ => Real.exp (tilt/2*y)/y) atTop atTop := by
    simpa only [Real.rpow_one] using tendsto_exp_mul_div_rpow_atTop 1 (tilt/2) (by positivity)
  have hGrowth : Tendsto (fun y : ℝ => C*(Real.exp (tilt/2*y)/y)) atTop atTop := hGrowth₀.const_mul_atTop hC
  have hM : Tendsto (expOUNormalizedVariance v tilt) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (-(tilt^2*(v:ℝ)/2)) (tendsto_id.const_mul_atTop hTilt)
    change Tendsto (fun y => Real.exp (tilt*y-tilt^2*(v:ℝ)/2)) atTop atTop
    simpa only [Function.comp_def,sub_eq_add_neg,id_eq] using Real.tendsto_exp_atTop.comp h
  apply tendsto_atTop_mono' atTop _ hGrowth
  filter_upwards [eventually_ge_atTop (1:ℝ),hM.eventually_ge_atTop 2] with y hy hm
  have hm₀ : 0 < expOUNormalizedVariance v tilt y := Real.exp_pos _
  have hs : 0 < Real.sqrt (expOUNormalizedVariance v tilt y) := Real.sqrt_pos.mpr hm₀
  have hLower := div_le_div_of_nonneg_right (expOUCompensatingFactor_ge_tail_strip hv hTilt hy hm) hs.le
  have he : expOUNormalizedVariance v tilt y / Real.sqrt (expOUNormalizedVariance v tilt y) =
      Real.sqrt (expOUNormalizedVariance v tilt y) :=
    (div_eq_iff hs.ne').mpr (by rw [← sq,Real.sq_sqrt hm₀.le])
  have hS : Real.sqrt (expOUNormalizedVariance v tilt y) =
      Real.exp (-(tilt^2*(v:ℝ)/4))*Real.exp (tilt/2*y) := by
    rw [expOUNormalizedVariance,Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_add]
    congr 1
    ring
  refine le_trans ?_ hLower
  dsimp only [C]
  rw [show Real.exp (-(3/(2*(v:ℝ))))*expOUNormalizedVariance v tilt y/(2*y) /
      Real.sqrt (expOUNormalizedVariance v tilt y) =
      Real.exp (-(3/(2*(v:ℝ))))*(expOUNormalizedVariance v tilt y /
        Real.sqrt (expOUNormalizedVariance v tilt y))/(2*y) by ring, he,hS]
  apply le_of_eq
  ring

private theorem gaussianPDFReal_reflect (v : ℝ≥0) (m x : ℝ) :
    gaussianPDFReal (-m) v (-x) = gaussianPDFReal m v x := by
  simp only [gaussianPDFReal]
  congr 2
  ring

/-- Reflection changes the sign of the compensating flux and of the tilt,
leaving the normalized variance factor unchanged. -/
theorem expOUCompensatingFactor_reflect {v : ℝ≥0} (hv : v ≠ 0) (tilt y : ℝ) :
    expOUCompensatingFactor v (-tilt) (-y) = -expOUCompensatingFactor v tilt y ∧
      expOUNormalizedVariance v (-tilt) (-y) = expOUNormalizedVariance v tilt y := by
  have hVariance (x : ℝ) : expOUNormalizedVariance v (-tilt) (-x) = expOUNormalizedVariance v tilt x := by
    simp only [expOUNormalizedVariance]
    congr 1
    ring
  refine ⟨?_,hVariance y⟩
  rw [expOUCompensatingFactor_eq_tail hv,expOUCompensatingFactor,← neg_zero,
      gaussianPDFReal_reflect v 0 y,neg_zero]
  let d := fun z => gaussianPDFReal 0 v z-gaussianPDFReal (tilt*(v:ℝ)) v z
  have hReflect (z : ℝ) : (expOUNormalizedVariance v (-tilt) z-1)*gaussianPDFReal 0 v z = -d (-z) := by
    obtain h := hVariance (-z)
    rw [neg_neg] at h
    rw [h,sub_mul,one_mul]
    have he := gaussianPDFReal_reflect v 0 (-z)
    simp only [neg_zero,neg_neg] at he
    rw [he,expOUNormalizedVariance_mul_gaussianPDF hv]
    dsimp only [d]
    ring
  simp_rw [hReflect]
  rw [integral_neg,integral_comp_neg_Ioi,neg_neg,neg_div]

private theorem not_expOUCompensatingFactor_bounded_pos {v : ℝ≥0} (hv : v ≠ 0)
    {tilt D : ℝ} (hTilt : 0 < tilt) (hD : D ≠ 0) (C : ℝ) :
    ¬ ∀ y, |D*expOUCompensatingFactor v tilt y| ≤ C*Real.sqrt (expOUNormalizedVariance v tilt y) := by
  intro hBound
  obtain ⟨y,hy⟩ := ((tendsto_expOUCompensatingFactor_ratio_atTop hv hTilt).eventually_ge_atTop (C/|D|+1)).exists
  have hm : 0 < Real.sqrt (expOUNormalizedVariance v tilt y) := Real.sqrt_pos.mpr (Real.exp_pos _)
  have hD₀ : 0 < |D| := abs_pos.mpr hD
  have hC := hBound y
  rw [abs_mul] at hC
  have hUpper : expOUCompensatingFactor v tilt y/Real.sqrt (expOUNormalizedVariance v tilt y) ≤ C/|D| := by
    apply (le_div_iff₀ hD₀).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hm).mpr
    rw [mul_comm (expOUCompensatingFactor v tilt y) |D|]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hD₀.le).trans hC
  exact (not_le_of_gt (lt_add_one (C/|D|))) (hy.trans hUpper)

/-- For either sign of nonzero exponential tilt, nonzero price transport
cannot satisfy a uniform compensated correlation bound. The factor
volatility and scalar price variance can be absorbed in `C`. -/
theorem not_expOUCompensatingFactor_bounded {v : ℝ≥0} (hv : v ≠ 0)
    {tilt D : ℝ} (hTilt : tilt ≠ 0) (hD : D ≠ 0) (C : ℝ) :
    ¬ ∀ y, |D*expOUCompensatingFactor v tilt y| ≤ C*Real.sqrt (expOUNormalizedVariance v tilt y) := by
  rcases hTilt.lt_or_gt with hneg | hpos
  · intro h
    apply not_expOUCompensatingFactor_bounded_pos hv (neg_pos.mpr hneg) hD C
    intro y
    have hb := h (-y)
    obtain ⟨he,hvEq⟩ := expOUCompensatingFactor_reflect hv (-tilt) y
    simp only [neg_neg] at he hvEq
    simpa only [he,hvEq,mul_neg,abs_neg] using hb
  · exact not_expOUCompensatingFactor_bounded_pos hv hpos hD C

end DufetelleMath.MathematicalFinance
