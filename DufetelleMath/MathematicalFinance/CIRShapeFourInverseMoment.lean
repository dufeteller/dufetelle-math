/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRShapeFourInverseLaplaceBound

/-! Passing from the affine shape-four transform to a finite inverse moment. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The noncentral shape-four Laplace transform determines a finite
inverse first moment, with the explicit scale and noncentrality bound. -/
theorem integral_inv_le_of_cirShapeFourLaplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hPos : ∀ᵐ w ∂μ, 0 < Y w) {c m : ℝ} (hc : 0 ≤ c) (hK : 0 < m+2*c)
    (hLaplace : ∀ z > 0, (∫⁻ w, ENNReal.ofReal (Real.exp (-(Y w*z))) ∂μ) ≤
      ENNReal.ofReal (cirShapeFourLaplace c m z)) :
    Integrable (fun w => (Y w)⁻¹) μ ∧ (∫ w, (Y w)⁻¹ ∂μ) ≤ (m+2*c)⁻¹ := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (z : ℝ × Ω) := ENNReal.ofReal (Real.exp (-(Y z.2*z.1)))
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have hInt (w : Ω) (hw : 0 < Y w) : (∫⁻ z, F (z,w) ∂ν) = ENNReal.ofReal (Y w)⁻¹ := by
    have hi : IntegrableOn (fun z : ℝ => Real.exp (-(Y w*z))) (Ioi 0) := by
      simpa only [Real.rpow_zero,one_mul,Real.rpow_one,neg_mul] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (by norm_num) (by norm_num) hw
    have he : (∫ z in Ioi (0 : ℝ), Real.exp (-(Y w*z))) = (Y w)⁻¹ := by
      simpa only [sub_self,Real.rpow_zero,one_mul,Real.rpow_one,Real.Gamma_one,one_div,mul_one] using
        Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (by norm_num) hw
    rw [← he]
    exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _)).symm
  have hBound : (∫⁻ w, ENNReal.ofReal (Y w)⁻¹ ∂μ) ≤ ENNReal.ofReal (m+2*c)⁻¹ := by
    calc
      _ = ∫⁻ w, ∫⁻ z, F (z,w) ∂ν ∂μ := lintegral_congr_ae (hPos.mono fun w h => (hInt w h).symm)
      _ = ∫⁻ z, ∫⁻ w, F (z,w) ∂μ ∂ν := (lintegral_lintegral_swap hF.aemeasurable).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (cirShapeFourLaplace c m z) ∂ν := lintegral_mono_ae
        ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => hLaplace z hz)
      _ ≤ _ := lintegral_cirShapeFourLaplace_le hc hK
  have hY₀ : ∀ᵐ w ∂μ, 0 ≤ (Y w)⁻¹ := hPos.mono fun w hw => inv_nonneg.mpr hw.le
  have hi : Integrable (fun w => (Y w)⁻¹) μ := ⟨hY.inv.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hY₀).mpr (hBound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hK.le)).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi hY₀]

/-- The published `ν = 4` deterministic entrance has inverse moment at
most 50 on every date, if its exact affine marginal Laplace formula holds. -/
theorem integral_hestonFactor_inv_le_fifty_of_affineLaplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hPos : ∀ᵐ w ∂μ, 0 < Y w) {t : ℝ} (ht : 0 ≤ t)
    (hLaplace : ∀ z > 0, (∫⁻ w, ENNReal.ofReal (Real.exp (-(Y w*z))) ∂μ) ≤ ENNReal.ofReal
      (cirShapeFourLaplace ((1/100)*(1-Real.exp (-2*t))) ((1/25)*Real.exp (-2*t)) z)) :
    Integrable (fun w => (Y w)⁻¹) μ ∧ (∫ w, (Y w)⁻¹ ∂μ) ≤ 50 := by
  let c := (1/100 : ℝ)*(1-Real.exp (-2*t))
  let m := (1/25 : ℝ)*Real.exp (-2*t)
  have hE : Real.exp (-2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (sub_nonneg.mpr hE)
  have hK : 1/50 ≤ m+2*c := by
    dsimp only [m,c]
    linarith only [Real.exp_nonneg (-2*t)]
  obtain ⟨hi,hb⟩ := integral_inv_le_of_cirShapeFourLaplace hY hPos hc
    ((by norm_num : (0 : ℝ) < 1/50).trans_le hK) hLaplace
  have h := (inv_le_inv₀ ((by norm_num : (0 : ℝ) < 1/50).trans_le hK) (by norm_num)).mpr hK
  exact ⟨hi,hb.trans (by simpa using h)⟩

end DufetelleMath.MathematicalFinance
