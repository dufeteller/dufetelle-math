/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ConditionalMomentComparison
import LSV.Core

/-! Conditional relative-score estimates common to the classical and
weak–strong relative entropy arguments. -/

open MeasureTheory Set Filter

noncomputable section

namespace LSV.CommonMarginal

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

private theorem weighted_absolute_score (w f : Y → ℝ)
    (hw : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w) (hm : (∫ y, w y ∂μ)=1)
    (hf : AEStronglyMeasurable f μ) (hs : Integrable (fun y => w y*(f y)^2) μ) :
    Integrable (fun y => w y*|f y|) μ ∧
      (∫ y, w y*|f y| ∂μ) ≤ Real.sqrt (∫ y, w y*(f y)^2 ∂μ) := by
  have ha : Integrable (fun y => w y*|f y|) μ := (hw.add hs).mono'
    (hw.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable hf)) (by
      filter_upwards [hw₀] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hy (abs_nonneg _))]
      have h := mul_le_mul_of_nonneg_left
        (show |f y| ≤ 1+(f y)^2 by nlinarith only [sq_abs (f y),sq_nonneg (|f y|-(1/2:ℝ))])
        hy
      simpa only [Pi.add_apply,mul_add,mul_one] using h)
  refine ⟨ha,?_⟩
  have hh := weighted_cauchy_schwarz (μ := μ) w (fun y => |f y|) (fun _ => 1) hw₀
    (by simpa only [sq_abs] using hs) (by simpa only [mul_one] using ha)
    (by simpa using hw)
  simp only [sq_abs,one_pow,mul_one,hm] at hh
  refine (sq_le_sq₀ ?_ (Real.sqrt_nonneg _)).mp ?_
  · exact integral_nonneg_of_ae (hw₀.mono (fun _ hy => mul_nonneg hy (abs_nonneg _)))
  rw [Real.sq_sqrt (integral_nonneg_of_ae (hw₀.mono (fun _ hy => mul_nonneg hy (sq_nonneg _))))]
  exact hh

/-- The conditional relative-entropy proof needs (hₓ) in both the
unweighted and variance-tilted conditional laws. A domination bound and
the identity for the common-marginal mean give all three estimates in
the book, with their original square-root constants. -/
theorem conditional_relative_score_bounds (π κ f : Y → ℝ) (c m H : ℝ)
    (hc : 0 ≤ c) (hπ : Integrable π μ) (hκ : Integrable κ μ)
    (hp : 0 ≤ᵐ[μ] π) (hk : 0 ≤ᵐ[μ] κ)
    (hp₁ : (∫ y, π y ∂μ)=1) (hk₁ : (∫ y, κ y ∂μ)=1)
    (hdom : ∀ᵐ y ∂μ, π y ≤ c*κ y) (hf : AEStronglyMeasurable f μ)
    (hI : Integrable (fun y => κ y*(f y-m)^2) μ)
    (hmean : |∫ y, π y*f y ∂μ| ≤ H) :
    let V := ∫ y, κ y*(f y-m)^2 ∂μ
    |m| ≤ H+Real.sqrt c*Real.sqrt V ∧
    (∫ y, κ y*|f y| ∂μ) ≤ H+(1+Real.sqrt c)*Real.sqrt V ∧
    (∫ y, π y*|f y| ∂μ) ≤ H+2*Real.sqrt c*Real.sqrt V := by
  intro V
  let G := fun y => f y-m
  have hG : AEStronglyMeasurable G μ := hf.sub aestronglyMeasurable_const
  have hpi : Integrable (fun y => π y*(G y)^2) μ := (hI.const_mul c).mono'
    (hπ.aestronglyMeasurable.mul (hG.pow 2)) (by
      filter_upwards [hp,hdom] with y hy hdom
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hy (sq_nonneg _)),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdom (sq_nonneg _))
  have hiV : (∫ y, π y*(G y)^2 ∂μ) ≤ c*V := by
    rw [← integral_const_mul]
    exact integral_mono_ae hpi (hI.const_mul c)
      (hdom.mono (fun y hy => by
        change π y*(G y)^2 ≤ c*(κ y*(G y)^2)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)))
  obtain ⟨hPa,hPb⟩ := weighted_absolute_score π G hπ hp hp₁ hG hpi
  obtain ⟨hKa,hKb⟩ := weighted_absolute_score κ G hκ hk hk₁ hG hI
  have hP : (∫ y, π y*|G y| ∂μ) ≤ Real.sqrt c*Real.sqrt V := by
    rw [← Real.sqrt_mul hc]
    exact hPb.trans (Real.sqrt_le_sqrt hiV)
  have htri (w : Y → ℝ) (hw : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w)
      (hw₁ : (∫ y, w y ∂μ)=1) (hwG : Integrable (fun y => w y*|G y|) μ) :
      (∫ y, w y*|f y| ∂μ) ≤ (∫ y, w y*|G y| ∂μ)+|m| := by
    have hsum : Integrable (fun y => w y*|G y|+w y*|m|) μ := hwG.add (hw.mul_const _)
    have hbd : ∀ᵐ y ∂μ, w y*|f y| ≤ w y*|G y|+w y*|m| := by
      filter_upwards [hw₀] with y hy
      rw [← mul_add]
      have hb : |f y| ≤ |G y|+|m| := by
        simpa only [G,sub_add_cancel] using abs_add_le (f y-m) m
      exact mul_le_mul_of_nonneg_left hb hy
    have hi : Integrable (fun y => w y*|f y|) μ := hsum.mono'
      (hw.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable hf)) (by
        filter_upwards [hw₀,hbd] with y hy hb
        rwa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hy (abs_nonneg _))])
    have ht := integral_mono_ae hi hsum hbd
    rwa [integral_add hwG (hw.mul_const _),integral_mul_const,hw₁,one_mul] at ht
  have hPiG : Integrable (fun y => π y*G y) μ := hPa.mono'
    (hπ.aestronglyMeasurable.mul hG) (by
      filter_upwards [hp] with y hy
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hy])
  have hint : (∫ y, π y*f y ∂μ)= (∫ y, π y*G y ∂μ)+m := by
    calc
      _ = ∫ y, π y*G y+π y*m ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun y => by dsimp [G]; ring)
      _ = _ := by rw [integral_add hPiG (hπ.mul_const _),integral_mul_const,hp₁,one_mul]
  have hm : |m| ≤ H+Real.sqrt c*Real.sqrt V := by
    rw [show m=(∫ y, π y*f y ∂μ)-(∫ y, π y*G y ∂μ) by linarith only [hint]]
    refine (abs_sub _ _).trans (add_le_add hmean ?_)
    apply abs_integral_le_integral_abs.trans
    have he : (∫ y, |π y*G y| ∂μ) = ∫ y, π y*|G y| ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp] with y hy
      rw [abs_mul,abs_of_nonneg hy]
    exact he.le.trans hP
  refine ⟨hm,?_,?_⟩
  · have hh := (htri κ hκ hk hk₁ hKa).trans (add_le_add hKb hm)
    linarith only [hh]
  · have hh := (htri π hπ hp hp₁ hPa).trans (add_le_add hP hm)
    linarith only [hh]

/-- Differentiating the common marginal gives the mean of the relative
price score under the first ordinary conditional law. The weighted
score identity is meaningful even when that law vanishes. -/
theorem conditional_relative_score_marginal_mean (π₁ π₂ d f₂ h : Y → ℝ) (F : ℝ)
    (h₁ : Integrable π₁ μ) (h₂ : Integrable π₂ μ) (hd : Integrable d μ)
    (hf : AEStronglyMeasurable f₂ μ) (hF : ∀ᵐ y ∂μ, ‖f₂ y‖ ≤ F)
    (hme : (∫ y, d y ∂μ) = ∫ y, π₂ y*f₂ y ∂μ)
    (he : ∀ᵐ y ∂μ, π₁ y*h y = d y-π₁ y*f₂ y) :
    (∫ y, π₁ y*h y ∂μ) = -(∫ y, (π₁ y-π₂ y)*f₂ y ∂μ) ∧
      |∫ y, π₁ y*h y ∂μ| ≤ F*(∫ y, |π₁ y-π₂ y| ∂μ) := by
  have i₁ := h₁.mul_bdd hf hF
  have i₂ := h₂.mul_bdd hf hF
  have hdiff : (∫ y, (π₁ y-π₂ y)*f₂ y ∂μ) =
      (∫ y, π₁ y*f₂ y ∂μ)-(∫ y, π₂ y*f₂ y ∂μ) := by
    simp_rw [sub_mul]
    exact integral_sub i₁ i₂
  have hm : (∫ y, π₁ y*h y ∂μ) = -(∫ y, (π₁ y-π₂ y)*f₂ y ∂μ) := by
    rw [integral_congr_ae he,integral_sub hd i₁,hme,hdiff]
    ring
  refine ⟨hm,?_⟩
  rw [hm,abs_neg]
  refine abs_integral_le_integral_abs.trans ?_
  have hi := (h₁.sub h₂).mul_bdd hf hF
  have hb : ∀ᵐ y ∂μ, |(π₁ y-π₂ y)*f₂ y| ≤ F*|π₁ y-π₂ y| := by
    filter_upwards [hF] with y hy
    rw [Real.norm_eq_abs] at hy
    rw [abs_mul,mul_comm F]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have hh := integral_mono_ae hi.abs ((h₁.sub h₂).abs.const_mul F) hb
  rwa [integral_const_mul] at hh

end LSV.CommonMarginal
