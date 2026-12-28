/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ConditionalProbabilityDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! A common mixture test weight for finite-contrast product fibres. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

/-- An integrable nonnegative density bounded by a multiple of a test
density has finite squared norm under the inverse test weight. -/
theorem lpNorm_density_div_sqrt_le_of_domination
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f P : Ω → ℝ)
    (hf : Integrable f μ) (hP : Measurable P) (hf₀ : ∀ᵐ w ∂μ, 0 ≤ f w)
    (hP₀ : ∀ᵐ w ∂μ, 0 < P w) {c : ℝ}
    (hDom : ∀ᵐ w ∂μ, f w ≤ c*P w) :
    let r := fun w => f w/Real.sqrt (P w)
    MemLp r 2 μ ∧ lpNorm r 2 μ ≤ Real.sqrt (c*(∫ w,f w ∂μ)) := by
  intro r
  have hm : AEStronglyMeasurable r μ := hf.aemeasurable.div
    (Real.continuous_sqrt.measurable.comp hP).aemeasurable |>.aestronglyMeasurable
  have hPoint : ∀ᵐ w ∂μ, ‖r w‖^2 ≤ c*f w := by
    filter_upwards [hf₀,hP₀,hDom] with w hf₀w hP₀w hw
    change ‖f w/Real.sqrt (P w)‖^2 ≤ c*f w
    rw [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt hP₀w.le]
    exact (div_le_iff₀ hP₀w).2 (by
      nlinarith only [mul_le_mul_of_nonneg_left hw hf₀w])
  have hI : Integrable (fun w => ‖r w‖^2) μ :=
    (hf.const_mul c).mono' (hm.norm.pow 2) (hPoint.mono (fun w hw => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hw))
  have hR : MemLp r 2 μ := (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).1
    (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hI)
  refine ⟨hR,?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [← one_div,← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  rw [← integral_const_mul]
  exact integral_mono_ae hI (hf.const_mul c) hPoint

/-- In a finite-contrast fibre, mixing in a strictly positive test
density makes the energy projection uniformly close to the exact
Gaussian-centred flux. The mixed test density changes only the norm,
while the physical variance normalizer remains fixed. -/
theorem finiteContrast_test_weight_projection_error
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (π θ m : Ω → ℝ) (hπm : Measurable π) (hθm : Measurable θ)
    (hπ : Integrable π μ) (hθ : Integrable θ μ)
    (hπ₀ : ∀ᵐ w ∂μ, 0 ≤ π w) (hθ₀ : ∀ᵐ w ∂μ, 0 < θ w)
    (hπ₁ : (∫ w,π w ∂μ) = 1) (hθ₁ : (∫ w,θ w ∂μ) = 1)
    {ε lo hi : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hlo : 0 < lo)
    (hmRange : ∀ᵐ w ∂μ, m w ∈ Set.Icc lo hi)
    (hmπ : Integrable (fun w => m w*π w) μ) (hmθ : Integrable (fun w => m w*θ w) μ)
    (hmπ₁ : (∫ w,m w*π w ∂μ) = 1) :
    let P := fun w => (1-ε)*π w+ε*θ w
    let dP := ∫ w,m w*P w ∂μ
    let err := fun w => (π w-P w/dP)/Real.sqrt (P w)
    dP ∈ Set.Icc lo hi ∧
    MemLp err 2 μ ∧
    lpNorm err 2 μ ≤ ε/(Real.sqrt (1-ε))+Real.sqrt ε+
      ε*max |hi-1| |lo-1|/lo := by
  intro P dP err
  have hε' : 0 < 1-ε := sub_pos.mpr hε₁
  have hPm : Measurable P := (hπm.const_mul (1-ε)).add (hθm.const_mul ε)
  have hP : Integrable P μ := (hπ.const_mul (1-ε)).add (hθ.const_mul ε)
  have hP₀ : ∀ᵐ w ∂μ, 0 < P w := by
    filter_upwards [hπ₀,hθ₀] with w hx hy
    exact add_pos_of_nonneg_of_pos (mul_nonneg hε'.le hx) (mul_pos hε hy)
  have hP₁ : (∫ w,P w ∂μ) = 1 := by
    change (∫ w,(1-ε)*π w+ε*θ w ∂μ) = _
    rw [integral_add (hπ.const_mul (1-ε)) (hθ.const_mul ε),integral_const_mul,integral_const_mul,hπ₁,hθ₁]
    ring
  have hmP : Integrable (fun w => m w*P w) μ := by
    have he := funext (fun w => show m w*P w = (1-ε)*(m w*π w)+ε*(m w*θ w) by dsimp only [P]; ring)
    rw [he]
    exact (hmπ.const_mul (1-ε)).add (hmθ.const_mul ε)
  have hRange (f : Ω → ℝ) (hf : Integrable f μ) (hf₁ : (∫ w,f w ∂μ) = 1)
      (hf₀ : ∀ᵐ w ∂μ, 0 ≤ f w) (h : Integrable (fun w => m w*f w) μ) :
      (∫ w,m w*f w ∂μ) ∈ Set.Icc lo hi := by
    have h₁ := integral_mono_ae (hf.const_mul lo) h (by
      filter_upwards [hmRange,hf₀] with w hw h₀
      exact mul_le_mul_of_nonneg_right hw.1 h₀)
    have h₂ := integral_mono_ae h (hf.const_mul hi) (by
      filter_upwards [hmRange,hf₀] with w hw h₀
      exact mul_le_mul_of_nonneg_right hw.2 h₀)
    exact ⟨by simpa only [integral_const_mul,hf₁,mul_one] using h₁,
      by simpa only [integral_const_mul,hf₁,mul_one] using h₂⟩
  have hdRange := hRange P hP hP₁ (hP₀.mono (fun _ h => h.le)) hmP
  have hd₀ : 0 < dP := hlo.trans_le hdRange.1
  let M := ∫ w,m w*θ w ∂μ
  have hM := hRange θ hθ hθ₁ (hθ₀.mono (fun _ h => h.le)) hmθ
  have hd : dP-1 = ε*(M-1) := by
    have he := funext (fun w => show m w*P w = (1-ε)*(m w*π w)+ε*(m w*θ w) by dsimp only [P]; ring)
    dsimp only [dP,M]
    rw [he,integral_add (hmπ.const_mul (1-ε)) (hmθ.const_mul ε),integral_const_mul,integral_const_mul,hmπ₁]
    ring
  have hErrD : |1-dP⁻¹| ≤ ε*max |hi-1| |lo-1|/lo := by
    have hStep : |M-1| ≤ max |hi-1| |lo-1| := abs_le.mpr
      ⟨by linarith only [hM.1,neg_abs_le (lo-1),le_max_right |hi-1| |lo-1|],
        by linarith only [hM.2,le_abs_self (hi-1),le_max_left |hi-1| |lo-1|]⟩
    rw [show 1-dP⁻¹ = (dP-1)/dP by field_simp,abs_div,abs_of_pos hd₀,hd,abs_mul,abs_of_pos hε]
    exact div_le_div₀ (mul_nonneg hε.le ((abs_nonneg _).trans (le_max_left _ _))) (mul_le_mul_of_nonneg_left hStep hε.le)
      hlo hdRange.1
  let U := fun w => π w/Real.sqrt (P w)
  let V := fun w => θ w/Real.sqrt (P w)
  let W := fun w => P w/Real.sqrt (P w)
  obtain ⟨hU,hUL⟩ := lpNorm_density_div_sqrt_le_of_domination μ π P hπ hPm hπ₀ hP₀
    (c := (1-ε)⁻¹) (by
      filter_upwards [hπ₀,hθ₀] with w hπw hθw
      have hp : (1-ε)*π w ≤ P w := le_add_of_nonneg_right (mul_nonneg hε.le hθw.le)
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hε').2 (by simpa only [mul_comm] using hp))
  obtain ⟨hV,hVL⟩ := lpNorm_density_div_sqrt_le_of_domination μ θ P hθ hPm
    (hθ₀.mono (fun _ h => h.le)) hP₀ (c := ε⁻¹) (by
      filter_upwards [hπ₀,hθ₀] with w hπw hθw
      have hp : ε*θ w ≤ P w := le_add_of_nonneg_left (mul_nonneg hε'.le hπw)
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hε).2 (by simpa only [mul_comm] using hp))
  obtain ⟨hW,hWL⟩ := lpNorm_density_div_sqrt_le_of_domination μ P P hP hPm
    (hP₀.mono (fun _ h => h.le)) hP₀ (c := 1)
    (ae_of_all _ (fun w => by rw [one_mul]))
  have hDecomp : err = ε • U-ε • V+(1-dP⁻¹) • W := by
    funext w
    change (π w-P w/dP)/Real.sqrt (P w) = ε*(π w/Real.sqrt (P w))-
      ε*(θ w/Real.sqrt (P w))+(1-dP⁻¹)*(P w/Real.sqrt (P w))
    dsimp only [P]
    rw [div_eq_mul_inv _ dP]
    ring
  have hU' : lpNorm U 2 μ ≤ (Real.sqrt (1-ε))⁻¹ := by
    simpa only [hπ₁,mul_one,Real.sqrt_inv] using hUL
  have hV' : lpNorm V 2 μ ≤ (Real.sqrt ε)⁻¹ := by
    simpa only [hθ₁,mul_one,Real.sqrt_inv] using hVL
  have hW' : lpNorm W 2 μ ≤ 1 := by simpa only [hP₁,mul_one,Real.sqrt_one] using hWL
  have hεS : ε*(Real.sqrt ε)⁻¹ = Real.sqrt ε := by
    have hs := Real.sqrt_pos.2 hε
    rw [← div_eq_mul_inv,div_eq_iff hs.ne',← sq,Real.sq_sqrt hε.le]
  rw [hDecomp]
  refine ⟨hdRange,((hU.const_smul ε).sub (hV.const_smul ε)).add (hW.const_smul _),?_⟩
  calc
    _ ≤ lpNorm (ε • U-ε • V) 2 μ+lpNorm ((1-dP⁻¹) • W) 2 μ :=
      lpNorm_add_le ((hU.const_smul ε).sub (hV.const_smul ε)) (by norm_num)
    _ ≤ lpNorm (ε • U) 2 μ+lpNorm (ε • V) 2 μ+lpNorm ((1-dP⁻¹) • W) 2 μ :=
      add_le_add (lpNorm_sub_le (hU.const_smul ε) (g := ε • V) (by norm_num)) le_rfl
    _ ≤ ε*(Real.sqrt (1-ε))⁻¹+ε*(Real.sqrt ε)⁻¹+(ε*max |hi-1| |lo-1|/lo)*1 := by
      simp only [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos hε]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hU' hε.le) (mul_le_mul_of_nonneg_left hV' hε.le))
        (mul_le_mul hErrD hW' lpNorm_nonneg (div_nonneg (mul_nonneg hε.le ((abs_nonneg _).trans (le_max_left _ _))) hlo.le))
    _ = _ := by simp only [hεS,mul_one,div_eq_mul_inv]

/-- The mixture weight can be chosen independently of the reference
fibre so the exact projection error uses at most half the energy gap. -/
theorem exists_finiteContrast_test_weight_tolerance {lo hi A gap : ℝ}
    (hlo : 0 < lo) (hA : 0 ≤ A) (hgap : 0 < gap) :
    ∃ ε ∈ Ioc (0 : ℝ) (1/2),
      A*(ε/Real.sqrt (1-ε)+Real.sqrt ε+ε*max |hi-1| |lo-1|/lo) ≤ gap/2 := by
  let M := max |hi-1| |lo-1|/lo
  have hM : 0 ≤ M := div_nonneg ((abs_nonneg _).trans (le_max_left _ _)) hlo.le
  let δ := min 1 (gap/(2*(1+A*(3+M))))
  have hDen : 0 < 2*(1+A*(3+M)) := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hgap hDen)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  let ε := δ^2/2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε₁ : ε ≤ 1/2 := div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ hδ.le hδ₁ 2).trans_eq (one_pow _)) (by norm_num)
  have hs : Real.sqrt ε ≤ δ := by
    rw [Real.sqrt_le_left hδ.le]
    exact div_le_self (sq_nonneg δ) (by norm_num)
  have hεs : ε ≤ Real.sqrt ε := by
    apply (Real.le_sqrt hε.le hε.le).2
    nlinarith only [mul_nonneg hε.le (show 0 ≤ 1-ε by linarith)]
  have hHalf : (1 : ℝ)/2 ≤ Real.sqrt (1-ε) := by
    apply (Real.le_sqrt (by norm_num) (by linarith)).2
    nlinarith only [hε₁]
  have hDiv : ε/Real.sqrt (1-ε) ≤ 2*ε := by
    refine (div_le_iff₀ (Real.sqrt_pos.2 (by linarith))).2 ?_
    have h := mul_le_mul_of_nonneg_left hHalf (show 0 ≤ 2*ε by positivity)
    linarith only [h]
  have hδB : δ ≤ gap/(2*(1+A*(3+M))) := min_le_right _ _
  have hProd : A*(3+M)*δ ≤ gap/2 := by
    have h₁ := mul_le_mul_of_nonneg_left hδB
      (mul_nonneg hA (show 0 ≤ 3+M by positivity))
    refine h₁.trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDen).2
    nlinarith only [hgap]
  refine ⟨ε,⟨hε,hε₁⟩,?_⟩
  rw [show ε*max |hi-1| |lo-1|/lo = ε*M by dsimp only [M]; ring]
  calc
    _ ≤ A*(2*ε+Real.sqrt ε+ε*M) := by gcongr
    _ ≤ A*(2*Real.sqrt ε+Real.sqrt ε+Real.sqrt ε*M) := by gcongr
    _ = A*(3+M)*Real.sqrt ε := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (mul_nonneg hA (by positivity))).trans hProd

/-- Dividing by the test density under its own probability law gives the
same L² norm as dividing by its square root under the base measure. -/
theorem finiteContrast_density_ratio_norm
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P f : Ω → ℝ)
    (hP : Measurable P) (hf : Measurable f) (hPos : ∀ᵐ x ∂μ, 0 < P x)
    (hLp : MemLp (fun x => f x/Real.sqrt (P x)) 2 μ) :
    let ν := μ.withDensity (fun x => ENNReal.ofReal (P x))
    let z := fun x => f x/P x
    MemLp z 2 ν ∧ lpNorm z 2 ν = lpNorm (fun x => f x/Real.sqrt (P x)) 2 μ := by
  intro ν z
  let r := fun x => f x/Real.sqrt (P x)
  have hz : Measurable z := hf.div hP
  have hr : Measurable r := hf.div (Real.continuous_sqrt.measurable.comp hP)
  have hEq : (fun x => P x*‖z x‖^2) =ᵐ[μ] fun x => ‖r x‖^2 := by
    filter_upwards [hPos] with x h
    change P x*‖f x/P x‖^2 = ‖f x/Real.sqrt (P x)‖^2
    simp only [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt h.le]
    field_simp [h.ne']
  have hPos' := hPos.mono (fun _ h => h.le)
  have hI : Integrable (fun x => ‖r x‖^2) μ := by
    have h := (integrable_norm_rpow_iff hLp.aestronglyMeasurable (by norm_num) (by norm_num)).2 hLp
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h
  have hzI : Integrable (fun x => ‖z x‖^2) ν := by
    apply (integrable_withDensity_iff hP.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
    refine hI.congr ?_
    filter_upwards [hEq,hPos] with x hx h
    rw [ENNReal.toReal_ofReal h.le,mul_comm]
    exact hx.symm
  have hzLp : MemLp z 2 ν :=
    (integrable_norm_rpow_iff hz.aestronglyMeasurable (by norm_num) (by norm_num)).1
      (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hzI)
  refine ⟨hzLp,?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hz.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hr.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [LSV.integral_withDensity_ofReal μ P hP.aemeasurable hPos',integral_congr_ae hEq]

/-- The analytic test-weight estimate applies to the exact projection
defect expressed under the normalized test probability. -/
theorem finiteContrast_test_probability_projection_error
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (π θ m : Ω → ℝ) (hπm : Measurable π) (hθm : Measurable θ)
    (hπ : Integrable π μ) (hθ : Integrable θ μ)
    (hπ₀ : ∀ᵐ w ∂μ, 0 ≤ π w) (hθ₀ : ∀ᵐ w ∂μ, 0 < θ w)
    (hπ₁ : (∫ w,π w ∂μ) = 1) (hθ₁ : (∫ w,θ w ∂μ) = 1)
    {ε lo hi : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hlo : 0 < lo)
    (hmRange : ∀ᵐ w ∂μ, m w ∈ Icc lo hi)
    (hmπ : Integrable (fun w => m w*π w) μ) (hmθ : Integrable (fun w => m w*θ w) μ)
    (hmπ₁ : (∫ w,m w*π w ∂μ) = 1) :
    let P := fun w => (1-ε)*π w+ε*θ w
    let dP := ∫ w,m w*P w ∂μ
    let ν := μ.withDensity (fun x => ENNReal.ofReal (P x))
    let r := fun w => π w/P w-dP⁻¹
    IsProbabilityMeasure ν ∧ MemLp r 2 ν ∧
      lpNorm r 2 ν ≤ ε/(Real.sqrt (1-ε))+Real.sqrt ε+ε*max |hi-1| |lo-1|/lo := by
  intro P dP ν r
  obtain ⟨_,hI,hB⟩ := finiteContrast_test_weight_projection_error μ π θ m hπm hθm hπ hθ hπ₀ hθ₀
    hπ₁ hθ₁ hε hε₁ hlo hmRange hmπ hmθ hmπ₁
  have hPm : Measurable P := (hπm.const_mul (1-ε)).add (hθm.const_mul ε)
  have hP : Integrable P μ := (hπ.const_mul (1-ε)).add (hθ.const_mul ε)
  have hP₀ : ∀ᵐ w ∂μ, 0 < P w := by
    filter_upwards [hπ₀,hθ₀] with w hp ht
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε₁.le) hp) (mul_pos hε ht)
  have hP₁ : ∫ w,P w ∂μ = 1 := by
    change (∫ w,(1-ε)*π w+ε*θ w ∂μ) = _
    rw [integral_add (hπ.const_mul (1-ε)) (hθ.const_mul ε),integral_const_mul,integral_const_mul,hπ₁,hθ₁]
    ring
  let f := fun x => π x-P x/dP
  obtain ⟨hRf,he⟩ := finiteContrast_density_ratio_norm μ P f hPm (hπm.sub (hPm.div_const dP)) hP₀ hI
  have hTransfer : (fun x => f x/P x) =ᵐ[ν] r := by
    have hPosν : ∀ᵐ x ∂ν, 0 < P x :=
      (withDensity_absolutelyContinuous μ _).ae_le hP₀
    filter_upwards [hPosν] with x hx
    dsimp only [f,r]
    field_simp [hx.ne']
  refine ⟨LSV.withDensity_probability μ P hP (hP₀.mono (fun _ h => h.le)) hP₁,hRf.ae_eq hTransfer,?_⟩
  have hNorm : lpNorm (fun x => f x/P x) 2 ν = lpNorm r 2 ν := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_congr_ae hTransfer]
  rw [← hNorm,he]
  exact hB

/-- A uniform positive admixture makes the projection defect small
enough to absorb for every fibre in the stated contrast band. -/
theorem exists_finiteContrast_test_probability_absorption
    {lo hi A gap : ℝ} (hlo : 0 < lo) (hA : 0 ≤ A) (hgap : 0 < gap) :
    ∃ ε ∈ Ioc (0 : ℝ) (1/2),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (π θ m : Ω → ℝ),
      Measurable π → Measurable θ → Integrable π μ → Integrable θ μ →
      (∀ᵐ w ∂μ, 0 ≤ π w) → (∀ᵐ w ∂μ, 0 < θ w) →
      ((∫ w,π w ∂μ) = 1) → ((∫ w,θ w ∂μ) = 1) →
      (∀ᵐ w ∂μ, m w ∈ Icc lo hi) →
      Integrable (fun w => m w*π w) μ → Integrable (fun w => m w*θ w) μ →
      ((∫ w,m w*π w ∂μ) = 1) →
      let P := fun w => (1-ε)*π w+ε*θ w
      let dP := ∫ w,m w*P w ∂μ
      let ν := μ.withDensity (fun x => ENNReal.ofReal (P x))
      let r := fun w => π w/P w-dP⁻¹
      IsProbabilityMeasure ν ∧ MemLp r 2 ν ∧ A*lpNorm r 2 ν ≤ gap/2 := by
  obtain ⟨ε,hε,hSmall⟩ := exists_finiteContrast_test_weight_tolerance hlo hA hgap
  refine ⟨ε,hε,?_⟩
  intro Ω meas μ π θ m hπm hθm hπ hθ hπ₀ hθ₀ hπ₁ hθ₁ hmRange hmπ hmθ hmπ₁ P dP ν r
  obtain ⟨hP,hLp,hBound⟩ := finiteContrast_test_probability_projection_error μ π θ m hπm hθm
    hπ hθ hπ₀ hθ₀ hπ₁ hθ₁ hε.1 (hε.2.trans_lt (by norm_num)) hlo hmRange hmπ hmθ hmπ₁
  exact ⟨hP,hLp,(mul_le_mul_of_nonneg_left hBound hA).trans hSmall⟩

end DufetelleMath.MathematicalFinance
