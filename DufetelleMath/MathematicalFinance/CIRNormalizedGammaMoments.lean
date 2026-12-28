/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.GammaPowerMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Normalized gamma moments for CIR compensation and weak flux estimates. -/

open MeasureTheory ProbabilityTheory DufetelleMath.Probability

namespace DufetelleMath.MathematicalFinance

/-- The factor divided by its gamma mean has first moment one, second
moment `1 + 1 / shape`, and inverse moment `shape / (shape - 1)`. -/
theorem cirGammaNormalizedWeight_moments {shape rate : ℝ} (hshape : 1 < shape) (hrate : 0 < rate) :
    let μ := gammaMeasure shape rate
    let m := fun x : ℝ => x / (shape/rate)
    MemLp m 2 μ ∧ (∫ x, m x ∂μ) = 1 ∧ (∫ x, (m x)^2 ∂μ) = 1+1/shape ∧
      Integrable (fun x => (m x)⁻¹) μ ∧ (∫ x, (m x)⁻¹ ∂μ) = shape/(shape-1) := by
  intro μ m
  have hshape₀ : 0 < shape := by linarith
  have hprior : 0 < shape-1 := sub_pos.mpr hshape
  have hmean₀ : 0 < shape/rate := div_pos hshape₀ hrate
  have hGamma₀ := (Real.Gamma_pos_of_pos hshape₀).ne'
  have hGammaPrior := (Real.Gamma_pos_of_pos hprior).ne'
  have hPow (n : ℕ) : (∫ x, (x : ℝ)^n ∂μ) =
      Real.Gamma (shape+(n:ℝ)) / (Real.Gamma shape * rate^n) := by
    simpa only [Real.rpow_natCast] using
      integral_gammaMeasure_rpow (a := shape) (r := rate) (t := (n : ℝ)) hshape₀ hrate (by positivity)
  have hPow2I : Integrable (fun x : ℝ => x^2) μ := by
    simpa only [Real.rpow_two] using
      integrable_gammaMeasure_rpow (a := shape) (r := rate) (t := 2) hshape₀ hrate (by positivity)
  have h2I : Integrable (fun x => (m x)^2) μ := by
    change Integrable (fun x : ℝ => (x/(shape/rate))^2) μ
    have hrpow : Integrable (fun x : ℝ => x^2 / (shape/rate)^2) μ :=
      hPow2I.div_const ((shape/rate)^2)
    simpa only [div_pow] using hrpow
  have hmMeas : Measurable m := measurable_id.div_const (shape/rate)
  have hmLp : MemLp m 2 μ := (memLp_two_iff_integrable_sq (μ := μ) hmMeas.aestronglyMeasurable).mpr h2I
  have hm1 : (∫ x, m x ∂μ) = 1 := by
    have he : (∫ x, x ∂μ) = Real.Gamma (shape+1)/(Real.Gamma shape * rate) := by
      simpa only [pow_one, Nat.cast_one] using hPow 1
    simp only [m,integral_div, he, Real.Gamma_add_one hshape₀.ne']
    field_simp
  have hm2 : (∫ x, (m x)^2 ∂μ) = 1+1/shape := by
    have he : Real.Gamma (shape+2) = (shape+1)*shape*Real.Gamma shape := by
      rw [show shape+2 = shape+1+1 by ring,
        Real.Gamma_add_one (by positivity : shape+1 ≠ 0), Real.Gamma_add_one hshape₀.ne']
      ring
    have h := hPow 2
    simp only [Nat.cast_ofNat,he] at h
    simp only [m,div_pow,integral_div,h]
    field_simp
  have hinv (x : ℝ) : x ^ (-1 : ℝ) = x⁻¹ := by
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num,Real.rpow_intCast,zpow_neg_one]
  have hmInvI : Integrable (fun x : ℝ => x⁻¹) μ := by
    simpa only [hinv] using integrable_gammaMeasure_rpow
      (a := shape) (r := rate) (t := -1) hshape₀ hrate (by linarith)
  have hscale (x : ℝ) : (m x)⁻¹ = (shape/rate)*x⁻¹ := by
    change (x/(shape/rate))⁻¹ = _
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
  refine ⟨hmLp,hm1,hm2,?_,?_⟩
  · simpa only [hscale] using hmInvI.const_mul (shape/rate)
  · have h := integral_gammaMeasure_rpow (a := shape) (r := rate) (t := -1) hshape₀ hrate (by linarith)
    have he : Real.Gamma shape = (shape-1)*Real.Gamma (shape-1) := by
      have he := Real.Gamma_add_one hprior.ne'
      rwa [sub_add_cancel] at he
    have hIntegral : (∫ x, x⁻¹ ∂μ) = Real.Gamma (shape-1)/((shape-1)*Real.Gamma (shape-1)*rate⁻¹) := by
      simpa only [Real.rpow_neg_one,show shape + -1 = shape-1 by ring,he] using h
    simp_rw [hscale,integral_const_mul]
    rw [hIntegral]
    field_simp

private theorem ae_nonneg_gammaMeasure (shape rate : ℝ) :
    ∀ᵐ x ∂gammaMeasure shape rate, 0 ≤ x := by
  rw [ae_iff]
  change gammaMeasure shape rate {x | ¬ 0 ≤ x} = 0
  simp only [not_le]
  change gammaMeasure shape rate (Set.Iio 0) = 0
  rw [gammaMeasure,withDensity_apply _ measurableSet_Iio]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  change x < 0 at hx
  simp [gammaPDF,gammaPDFReal,not_le.mpr hx]

/-- The factor pivot controls the weighted variation displacement of a
signed score with the sharp Cauchy–Schwarz coefficient from §18. -/
theorem cirGammaNormalizedWeight_integral_abs_le {shape rate : ℝ} (hshape : 1 < shape) (hrate : 0 < rate)
    {f : ℝ → ℝ} (hf : MemLp f 2 (gammaMeasure shape rate)) :
    let μ := gammaMeasure shape rate
    let m := fun x : ℝ => x/(shape/rate)
    Integrable (fun x => (1+m x)*|f x|) μ ∧
      (∫ x, (1+m x)*|f x| ∂μ) ≤ Real.sqrt (4+1/shape) * Real.sqrt (∫ x, (f x)^2 ∂μ) := by
  intro μ m
  have hshape₀ : 0 < shape := by linarith
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hshape₀ hrate
  obtain ⟨hm,hm1,hm2,_,_⟩ := cirGammaNormalizedWeight_moments hshape hrate
  let b := fun x => 1+m x
  have hb : MemLp b 2 μ := (memLp_const (1:ℝ)).add hm
  have hfAbs : MemLp (fun x => |f x|) 2 μ := by simpa only [Real.norm_eq_abs] using hf.norm
  have hI : Integrable (fun x => b x*|f x|) μ := memLp_one_iff_integrable.mp (hb.mul hfAbs)
  have hb₀ : 0 ≤ᵐ[μ] b := by
    filter_upwards [ae_nonneg_gammaMeasure shape rate] with x hx
    exact add_nonneg zero_le_one (div_nonneg hx (div_nonneg hshape₀.le hrate.le))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hb₀
    (ae_of_all _ fun x => abs_nonneg (f x)) (by simpa using hb) (by simpa using hfAbs)
  have hB : (∫ x, (b x)^2 ∂μ) = 4+1/shape := by
    have hbI : Integrable m μ := MemLp.integrable (by norm_num : (1:ENNReal) ≤ 2) hm
    have hb2I : Integrable (fun x => m x ^ 2) μ := hm.integrable_sq
    have he (x : ℝ) : (b x)^2 = 1+2*m x+(m x)^2 := by dsimp only [b]; ring
    simp_rw [he]
    rw [integral_add (f := fun x => 1+2*m x) ((integrable_const (1:ℝ)).add (hbI.const_mul 2)) hb2I,
      integral_add (f := fun _ => 1) (g := fun x => 2*m x) (integrable_const (1:ℝ)) (hbI.const_mul 2),
      integral_const_mul, integral_const, hm1, hm2]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  refine ⟨hI,?_⟩
  have h' : (∫ x, b x*|f x| ∂μ) ≤
      Real.sqrt (∫ x, (b x)^2 ∂μ) * Real.sqrt (∫ x, (f x)^2 ∂μ) := by
    simpa only [Real.rpow_two,Real.sqrt_eq_rpow,sq_abs] using h
  rwa [hB] at h'

end DufetelleMath.MathematicalFinance
