/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.RelativeScoreBounds
import LSV.StrongExistence.RelativeEntropyAbsorption

/-! Conditional estimates for the four remainders in the relative
entropy proof. The first conditional density may vanish. -/

open MeasureTheory Set Filter

noncomputable section

namespace LSV.CommonMarginal

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

theorem abs_integral_mul_bounded (f g : Y → ℝ) (B : ℝ)
    (hi : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ y ∂μ, ‖g y‖ ≤ B) :
    |∫ y, f y*g y ∂μ| ≤ B*(∫ y, |f y| ∂μ) := by
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hi.mul_bdd hg hb).abs (hi.abs.const_mul B) ?_
  filter_upwards [hb] with y hy
  rw [Real.norm_eq_abs] at hy
  rw [abs_mul,mul_comm B]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

/-- The four comparison terms after the mixed integration by parts.
The bound uses the separate calibrated moments and the tilted variance
of the relative price score. -/
theorem relative_fibre_remainders_estimate
    (a q D B m V : ℝ) (v π₁ π₂ h L₀ L₂ J : Y → ℝ)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hD : 1 ≤ D) (haD : a ≤ D)
    (hB : 0 ≤ B) (hm : 0 < m)
    (hD₁ : 2*V/m ≤ D) (hD₂ : Real.sqrt (V/m) ≤ D)
    (hD₃ : V/(2*m*Real.sqrt m) ≤ D) (hD₄ : (Real.sqrt m)⁻¹ ≤ D)
    (cv : AEStronglyMeasurable v μ) (bv : ∀ᵐ y ∂μ, v y ∈ Icc m V)
    (i₁ : Integrable π₁ μ) (i₂ : Integrable π₂ μ)
    (p₁ : 0 ≤ᵐ[μ] π₁) (p₂ : 0 ≤ᵐ[μ] π₂)
    (m₁ : (∫ y, π₁ y ∂μ)=1) (m₂ : (∫ y, π₂ y ∂μ)=1)
    (ch : AEStronglyMeasurable h μ)
    (cL₀ : AEStronglyMeasurable L₀ μ) (cL₂ : AEStronglyMeasurable L₂ μ)
    (cJ : AEStronglyMeasurable J μ)
    (bL₀ : ∀ᵐ y ∂μ, ‖L₀ y‖ ≤ B)
    (bL₂ : ∀ᵐ y ∂μ, ‖L₂ y‖ ≤ D*B)
    (bJ : ∀ᵐ y ∂μ, ‖J y‖ ≤ B)
    (ihπ : Integrable (fun y => π₁ y*h y) μ)
    (hmean : |∫ y, π₁ y*h y ∂μ| ≤ B*(∫ y, |π₁ y-π₂ y| ∂μ))
    (ihκ : Integrable (fun y => (v y*π₁ y/(∫ z, v z*π₁ z ∂μ))*h y) μ)
    (ihvar : let κ₁ := fun y => v y*π₁ y/(∫ z, v z*π₁ z ∂μ)
      let c := ∫ y, κ₁ y*h y ∂μ
      Integrable (fun y => κ₁ y*(h y-c)^2) μ) :
    let M₁ := ∫ y, v y*π₁ y ∂μ
    let M₂ := ∫ y, v y*π₂ y ∂μ
    let κ₁ := fun y => v y*π₁ y/M₁
    let κ₂ := fun y => v y*π₂ y/M₂
    let ζ := ∫ y, |π₁ y-π₂ y| ∂μ
    let c := ∫ y, κ₁ y*h y ∂μ
    let W := ∫ y, κ₁ y*(h y-c)^2 ∂μ
    let e := ∫ y, (κ₁ y-κ₂ y)*L₀ y ∂μ
    let I₂ := ∫ y, κ₁ y*h y*L₂ y ∂μ
    let I₃ := -(Real.sqrt M₁)⁻¹*(∫ y, (π₁ y-π₂ y)*J y ∂μ)
    let I₄ := ∫ y, π₁ y*h y*J y ∂μ
    let K := (D^2/2+D^3/2+D)*(1+D)+D*(1+2*D)
    0 ≤ W ∧
      a*q*e*c/2-a*q*(1-M₁/M₂)*I₂/2-q*c*I₃-
        q*((Real.sqrt M₁)⁻¹-(Real.sqrt M₂)⁻¹)*I₄ ≤
        K*q*(B*ζ*Real.sqrt W+B^2*ζ^2) := by
  intro M₁ M₂ κ₁ κ₂ ζ c W e I₂ I₃ I₄ K
  obtain ⟨hl₁,_,ik₁,ik₂,hk₁,_,_,hδk,hδ,hδr⟩ :=
    conditional_tilt_comparison hm v π₁ π₂ cv bv i₁ i₂ p₁ p₂ m₁ m₂
  have hM : 0 < M₁ := hm.trans_le hl₁.1
  have hV : 0 ≤ V := (hM.trans_le hl₁.2).le
  have hD₀ : 0 ≤ D := by linarith only [hD]
  have hζ : 0 ≤ ζ := integral_nonneg (fun _ => abs_nonneg _)
  have hc : 0 ≤ V/m := div_nonneg hV hm.le
  have k₁ : 0 ≤ᵐ[μ] κ₁ := by
    filter_upwards [p₁,bv] with y hp hv
    exact div_nonneg (mul_nonneg (hm.le.trans hv.1) hp) hM.le
  have hdom : ∀ᵐ y ∂μ, π₁ y ≤ (V/m)*κ₁ y := by
    filter_upwards [p₁,bv] with y hp hv
    change π₁ y ≤ V/m*(v y*π₁ y/M₁)
    have he : π₁ y ≤ (V/m)*(v y*π₁ y/M₁) := by
      have hvm : 1 ≤ V/m*(v y/M₁) := by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ hM).mpr
        rw [one_mul,← mul_div_right_comm (V) (v y) m]
        apply (le_div_iff₀ hm).mpr
        exact (mul_le_mul_of_nonneg_right hl₁.2 hm.le).trans (mul_le_mul_of_nonneg_left hv.1 hV)
      calc
        π₁ y = 1*π₁ y := (one_mul _).symm
        _ ≤ (V/m*(v y/M₁))*π₁ y := mul_le_mul_of_nonneg_right hvm hp
        _ = _ := by ring
    exact he
  have hv₀ : 0 ≤ W := integral_nonneg_of_ae (k₁.mono (fun _ hy => mul_nonneg hy (sq_nonneg _)))
  obtain ⟨hh,hκh,hπh⟩ :=
    conditional_relative_score_bounds π₁ κ₁ h (V/m) c (B*ζ)
      hc i₁ ik₁ p₁ k₁ m₁ hk₁ hdom ch ihvar hmean
  have hsqrt : 0 ≤ Real.sqrt W := Real.sqrt_nonneg _
  have hh' : |c| ≤ B*ζ+D*Real.sqrt W :=
    hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD₂ hsqrt))
  have he : |e| ≤ D*(B*ζ) := calc
    _ ≤ B*(∫ y, |κ₁ y-κ₂ y| ∂μ) := abs_integral_mul_bounded (κ₁-κ₂) L₀ B (ik₁.sub ik₂) cL₀ bL₀
    _ ≤ B*(D*ζ) := mul_le_mul_of_nonneg_left
      (hδk.trans (mul_le_mul_of_nonneg_right hD₁ hζ)) hB
    _ = _ := by ring
  have h₂ : |I₂| ≤ D*B*(B*ζ+(1+D)*Real.sqrt W) := by
    have hi₂ := abs_integral_mul_bounded _ L₂ _ ihκ cL₂ bL₂
    have hnorm : (∫ y, |κ₁ y*h y| ∂μ)=∫ y, κ₁ y*|h y| ∂μ := by
      apply integral_congr_ae
      filter_upwards [k₁] with y hy
      rw [abs_mul,abs_of_nonneg hy]
    exact hi₂.trans ((congrArg (fun r => D*B*r) hnorm).le.trans
      (mul_le_mul_of_nonneg_left (hκh.trans (by gcongr)) (mul_nonneg hD₀ hB)))
  have h₃ : |I₃| ≤ D*(B*ζ) := by
    have hpair := abs_integral_mul_bounded (π₁-π₂) J B (i₁.sub i₂) cJ bJ
    have hroot :
        (Real.sqrt M₁)⁻¹ ≤ D :=
      (inv_anti₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt hl₁.1)).trans hD₄
    dsimp only [I₃]
    rw [abs_mul,abs_neg,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg M₁))]
    exact mul_le_mul hroot hpair (abs_nonneg _) hD₀
  have h₄ : |I₄| ≤ B*(B*ζ+2*D*Real.sqrt W) := by
    have hi₄ := abs_integral_mul_bounded _ J B ihπ cJ bJ
    have hnorm : (∫ y, |π₁ y*h y| ∂μ)=∫ y, π₁ y*|h y| ∂μ := by
      apply integral_congr_ae
      filter_upwards [p₁] with y hy
      rw [abs_mul,abs_of_nonneg hy]
    exact hi₄.trans ((congrArg (fun r => B*r) hnorm).le.trans
      (mul_le_mul_of_nonneg_left (hπh.trans (by gcongr)) hB))
  have hδ' : |1-M₁/M₂| ≤ D*ζ :=
    hδ.trans (mul_le_mul_of_nonneg_right (by rw [mul_div_assoc] at hD₁; linarith only [hD₁,hc]) hζ)
  have hδr' := hδr.trans (mul_le_mul_of_nonneg_right hD₃ hζ)
  refine ⟨hv₀,?_⟩
  have h := relative_fibre_four_remainders_bound a q D B ζ W e c
    (1-M₁/M₂) ((Real.sqrt M₁)⁻¹-(Real.sqrt M₂)⁻¹) I₂ I₃ I₄
    ha hq hD haD hB hζ he hh' hδ' hδr' h₂ h₃ h₄
  have h₁' := le_abs_self (a*q*e*c/2)
  have h₂' := le_abs_self (-a*q*(1-M₁/M₂)*I₂/2)
  have h₃' := le_abs_self (-q*c*I₃)
  have h₄' := le_abs_self (-q*((Real.sqrt M₁)⁻¹-(Real.sqrt M₂)⁻¹)*I₄)
  change |a*q*e*c/2| + |-a*q*(1-M₁/M₂)*I₂/2| + |-q*c*I₃| +
    |-q*((Real.sqrt M₁)⁻¹-(Real.sqrt M₂)⁻¹)*I₄| ≤ K*q*(B*ζ*Real.sqrt W+B^2*ζ^2) at h
  linarith only [h,h₁',h₂',h₃',h₄']

end LSV.CommonMarginal
