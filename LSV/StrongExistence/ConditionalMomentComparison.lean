/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ConditionalPinsker
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Stability of the two conditional tilts in the relative-entropy proof. -/

open MeasureTheory Set Filter
noncomputable section
namespace LSV.CommonMarginal

private theorem abs_inv_sqrt_sub_le {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |(Real.sqrt x)⁻¹-(Real.sqrt y)⁻¹| ≤ |x-y|/(2*m*Real.sqrt m) := by
  have hx' := hm.trans_le hx
  have hy' := hm.trans_le hy
  let r := Real.sqrt x
  let s := Real.sqrt y
  let a := Real.sqrt m
  have hr : 0 < r := Real.sqrt_pos.mpr hx'
  have hs : 0 < s := Real.sqrt_pos.mpr hy'
  have ha : 0 < a := Real.sqrt_pos.mpr hm
  have rs : a ≤ r := Real.sqrt_le_sqrt hx
  have ss : a ≤ s := Real.sqrt_le_sqrt hy
  have hr2 : r^2=x := Real.sq_sqrt hx'.le
  have hs2 : s^2=y := Real.sq_sqrt hy'.le
  have ha2 : a^2=m := Real.sq_sqrt hm.le
  change |r⁻¹-s⁻¹| ≤ |x-y|/(2*m*a)
  have he : r⁻¹-s⁻¹ = -(x-y)/(r*s*(r+s)) := by
    rw [← hr2,← hs2]
    field_simp [hr.ne',hs.ne',(add_pos hr hs).ne']
    ring
  rw [he,abs_div,abs_neg,abs_of_pos (mul_pos (mul_pos hr hs) (add_pos hr hs))]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  have h := mul_le_mul (mul_le_mul rs ss ha.le hr.le) (add_le_add rs ss) (by positivity)
    (mul_nonneg hr.le hs.le)
  calc
    2*m*a = a*a*(a+a) := by rw [← ha2]; ring
    _ ≤ _ := h

/-- Both tilted factor densities keep their own normalizing moments. These
are the total-variation estimates preceding (15.32), with no smallness
assumption and with nonnegative densities allowed to vanish. -/
theorem conditional_tilt_comparison {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {m V : ℝ} (hm : 0 < m) (v p₁ p₂ : Y → ℝ)
    (hv : AEStronglyMeasurable v μ) (hv' : ∀ᵐ y ∂μ, v y ∈ Icc m V)
    (i₁ : Integrable p₁ μ) (i₂ : Integrable p₂ μ)
    (n₁ : ∀ᵐ y ∂μ, 0 ≤ p₁ y) (n₂ : ∀ᵐ y ∂μ, 0 ≤ p₂ y)
    (h₁ : (∫ y, p₁ y ∂μ)=1) (h₂ : (∫ y, p₂ y ∂μ)=1) :
    let M₁ := ∫ y, v y*p₁ y ∂μ
    let M₂ := ∫ y, v y*p₂ y ∂μ
    let κ₁ := fun y => v y*p₁ y/M₁
    let κ₂ := fun y => v y*p₂ y/M₂
    let ζ := ∫ y, |p₁ y-p₂ y| ∂μ
    M₁ ∈ Icc m V ∧ M₂ ∈ Icc m V ∧
    Integrable κ₁ μ ∧ Integrable κ₂ μ ∧ (∫ y, κ₁ y ∂μ)=1 ∧ (∫ y, κ₂ y ∂μ)=1 ∧
    |M₁-M₂| ≤ V*ζ ∧ (∫ y, |κ₁ y-κ₂ y| ∂μ) ≤ (2*V/m)*ζ ∧
    |1-M₁/M₂| ≤ (V/m)*ζ ∧
    |(Real.sqrt M₁)⁻¹-(Real.sqrt M₂)⁻¹| ≤ (V/(2*m*Real.sqrt m))*ζ := by
  intro M₁ M₂ κ₁ κ₂ ζ
  have bv : ∀ᵐ y ∂μ, ‖v y‖ ≤ V := hv'.mono (fun y h => (Real.norm_of_nonneg (hm.le.trans h.1)).le.trans h.2)
  have int (p : Y → ℝ) (i : Integrable p μ) : Integrable (fun y => v y*p y) μ := i.bdd_mul hv bv
  have vp₁ := int _ i₁
  have vp₂ := int _ i₂
  have moment (p : Y → ℝ) (i : Integrable p μ) (np : ∀ᵐ y ∂μ, 0 ≤ p y) (h : (∫ y, p y ∂μ)=1) :
      (∫ y, v y*p y ∂μ) ∈ Icc m V := by
    have low := integral_mono_ae (i.const_mul m) (int _ i)
      ((np.and hv').mono (fun y hy => mul_le_mul_of_nonneg_right hy.2.1 hy.1))
    have high := integral_mono_ae (int _ i) (i.const_mul V)
      ((np.and hv').mono (fun y hy => mul_le_mul_of_nonneg_right hy.2.2 hy.1))
    simpa only [mem_Icc,integral_const_mul,h,mul_one] using And.intro low high
  have b₁ := moment _ i₁ n₁ h₁
  have b₂ := moment _ i₂ n₂ h₂
  have pM₁ : 0 < M₁ := hm.trans_le b₁.1
  have pM₂ : 0 < M₂ := hm.trans_le b₂.1
  have iκ₁ : Integrable κ₁ μ := vp₁.div_const _
  have iκ₂ : Integrable κ₂ μ := vp₂.div_const _
  have mass₁ : (∫ y, κ₁ y ∂μ)=1 := by rw [integral_div]; exact div_self pM₁.ne'
  have mass₂ : (∫ y, κ₂ y ∂μ)=1 := by rw [integral_div]; exact div_self pM₂.ne'
  have iP : Integrable (fun y => |p₁ y-p₂ y|) μ := (i₁.sub i₂).abs
  have ivP : Integrable (fun y => v y*(p₁ y-p₂ y)) μ := int _ (i₁.sub i₂)
  have eM : M₁-M₂ = ∫ y, v y*(p₁ y-p₂ y) ∂μ := by simp only [M₁,M₂,mul_sub,integral_sub vp₁ vp₂]
  have bdM : |M₁-M₂| ≤ V*ζ := by
    rw [eM]
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono_ae ivP.abs (iP.const_mul V) (bv.mono (fun y hy => by
      change |v y*(p₁ y-p₂ y)| ≤ V*|p₁ y-p₂ y|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)))
    rwa [integral_const_mul] at h
  have bddiv : |1-M₁/M₂| ≤ V/m*ζ := by
    rw [show 1-M₁/M₂=(M₂-M₁)/M₂ by field_simp [pM₂.ne'],
      abs_div,abs_sub_comm,abs_of_pos pM₂]
    exact ((div_le_div_of_nonneg_right bdM pM₂.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans bdM) hm b₂.1)).trans_eq (by ring)
  refine ⟨b₁,b₂,iκ₁,iκ₂,mass₁,mass₂,bdM,?_,bddiv,?_⟩
  · have iB : Integrable (fun y => (V/M₁)*|p₁ y-p₂ y|) μ := iP.const_mul _
    have iC : Integrable (fun y => |M₁-M₂|/M₁*κ₂ y) μ := iκ₂.const_mul _
    have hi : Integrable (fun y => |κ₁ y-κ₂ y|) μ := (iκ₁.sub iκ₂).abs
    have hh := integral_mono_ae hi (iB.add iC) (by
      filter_upwards [hv',n₂] with y hv hy
      have hk₂ : 0 ≤ κ₂ y := div_nonneg (mul_nonneg (hm.le.trans hv.1) hy) pM₂.le
      have eb : κ₁ y-κ₂ y = (v y/M₁)*(p₁ y-p₂ y)-((M₁-M₂)/M₁)*κ₂ y := by
        dsimp only [κ₁,κ₂]
        field_simp [pM₁.ne',pM₂.ne']
        ring
      rw [eb]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg (hm.le.trans hv.1) pM₁.le),abs_of_nonneg hk₂,
        abs_div,abs_of_pos pM₁]
      exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv.2 pM₁.le)
        (abs_nonneg _)) le_rfl)
    change _ ≤ (∫ y, (V/M₁)*|p₁ y-p₂ y| + (|M₁-M₂|/M₁)*κ₂ y ∂μ) at hh
    rw [integral_add iB iC,integral_const_mul,integral_const_mul,mass₂,mul_one] at hh
    refine hh.trans ?_
    have zz : 0 ≤ ζ := integral_nonneg (fun _ => abs_nonneg _)
    have h₃ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (hm.le.trans (b₁.1.trans b₁.2)) hm b₁.1) zz
    have h₄ := (div_le_div_of_nonneg_right bdM pM₁.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans bdM) hm b₁.1)
    linear_combination h₃+h₄
  · exact ((abs_inv_sqrt_sub_le hm b₁.1 b₂.1).trans
      (div_le_div_of_nonneg_right bdM (by positivity))).trans_eq (by ring)

/-- The error (e) from the conditional logarithmic derivative is controlled
by conditional relative entropy, with both tilts taken at their own moments. -/
theorem conditional_centering_error_sq {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {m V B : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (v p₁ p₂ L₀ : Y → ℝ)
    (hv : AEStronglyMeasurable v μ) (bv : ∀ᵐ y ∂μ, v y ∈ Icc m V)
    (p₁m : Measurable p₁) (p₂m : Measurable p₂)
    (i₁ : Integrable p₁ μ) (i₂ : Integrable p₂ μ)
    (n₁ : ∀ᵐ y ∂μ, 0 ≤ p₁ y) (n₂ : ∀ᵐ y ∂μ, 0 < p₂ y)
    (h₁ : (∫ y, p₁ y ∂μ)=1) (h₂ : (∫ y, p₂ y ∂μ)=1)
    (ir : Integrable (fun y => p₁ y*Real.log (p₁ y/p₂ y)) μ)
    (hL : AEStronglyMeasurable L₀ μ) (hb : ∀ᵐ y ∂μ, ‖L₀ y‖ ≤ B) :
    let M₁ := ∫ y, v y*p₁ y ∂μ
    let M₂ := ∫ y, v y*p₂ y ∂μ
    let e := ∫ y, (v y*p₁ y/M₁-v y*p₂ y/M₂)*L₀ y ∂μ
    e^2 ≤ 2*(2*V/m)^2*B^2*(∫ y, p₁ y*Real.log (p₁ y/p₂ y) ∂μ) := by
  intro M₁ M₂ e
  let δ := fun y => v y*p₁ y/M₁-v y*p₂ y/M₂
  let ζ := ∫ y, |p₁ y-p₂ y| ∂μ
  let C := 2*V/m
  obtain ⟨hl,_,hκ₁,hκ₂,_,_,_,hz,_,_⟩ :=
    conditional_tilt_comparison hm v p₁ p₂ hv bv i₁ i₂ n₁ (n₂.mono (fun _ h => h.le)) h₁ h₂
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) (hm.le.trans (hl.1.trans hl.2))) hm.le
  have iδ : Integrable δ μ := hκ₁.sub hκ₂
  have iD := iδ.mul_bdd hL hb
  have iB : Integrable (fun y => B*|δ y|) μ := iδ.abs.const_mul _
  have hpoint : ∀ᵐ y ∂μ, |δ y*L₀ y| ≤ B*|δ y| := by
    filter_upwards [hb] with y hy
    rw [abs_mul,mul_comm (B:ℝ),← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have he : |e| ≤ B*(C*ζ) := calc
    _ ≤ ∫ y, |δ y*L₀ y| ∂μ := abs_integral_le_integral_abs
    _ ≤ B*(∫ y, |δ y| ∂μ) := by
      rw [← integral_const_mul]
      exact integral_mono_ae iD.abs iB hpoint
    _ ≤ _ := mul_le_mul_of_nonneg_left hz hB
  have hp := conditional_pinsker p₁ p₂ p₁m p₂m i₁ i₂ n₁ n₂ h₁ h₂ ir
  have he' := pow_le_pow_left₀ (abs_nonneg e) he 2
  rw [sq_abs,mul_pow,mul_pow] at he'
  calc
    e^2 ≤ B^2*C^2*ζ^2 := by linarith only [he']
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg (sq_nonneg B) (sq_nonneg C))
      dsimp only [C]
      linarith only [hh]

end LSV.CommonMarginal
