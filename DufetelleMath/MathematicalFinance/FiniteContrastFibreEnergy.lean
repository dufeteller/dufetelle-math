/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.FiniteContrastTestWeight
import DufetelleMath.MathematicalFinance.TangentPrincipalEnergy
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Centred tangent energy for a finite-contrast product fibre. -/

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

/-- A finite-contrast tilt of the test probability retains the sharp
raw-score factor from the centred Fisher inequality. -/
theorem finiteContrast_test_fibre_horizontal_energy
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m z : Ω → ℝ) (hm : Integrable m μ) (hz : Integrable z μ)
    (hmz : Integrable (fun w => m w*z w) μ) (hz₂ : Integrable (fun w => (z w)^2) μ)
    (hz₀ : (∫ w,z w ∂μ) = 0) {lo hi : ℝ} (hlo : 0 < lo)
    (hRange : ∀ᵐ w ∂μ, m w ∈ Set.Icc lo hi) :
    let d := ∫ w,m w ∂μ
    let b := (∫ w,m w*z w ∂μ)/d
    Integrable (fun w => m w*(z w-b)^2) μ →
    lo^2/hi*(∫ w,(z w)^2 ∂μ) ≤ ∫ w,m w*(z w-b)^2 ∂μ := by
  intro d b hEnergy
  have hdLo : lo ≤ d := by
    have h := integral_mono_ae (integrable_const lo) hm (hRange.mono (fun _ hw => hw.1))
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using h
  have hdHi : d ≤ hi := by
    have h := integral_mono_ae hm (integrable_const hi) (hRange.mono (fun _ hw => hw.2))
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using h
  have hd : 0 < d := hlo.trans_le hdLo
  have hhi : 0 < hi := hd.trans_le hdHi
  let w := fun x => m x/d
  have hw : Integrable w μ := hm.div_const d
  have hwpos : ∀ᵐ x ∂μ, 0 < w x := hRange.mono (fun _ hx => div_pos (hlo.trans_le hx.1) hd)
  have hwl : ∀ᵐ x ∂μ, lo/d ≤ w x := hRange.mono (fun _ hx => div_le_div_of_nonneg_right hx.1 hd.le)
  have hw1 : (∫ x,w x ∂μ) = 1 := by
    rw [integral_div]
    exact div_self hd.ne'
  have hwz : Integrable (fun x => w x*z x) μ := by
    convert hmz.div_const d using 1
    funext x
    dsimp only [w]
    ring
  have hb : tangentTiltedMean μ w z = b := by
    change (∫ x,w x*z x ∂μ) = (∫ x,m x*z x ∂μ)/d
    rw [← integral_div]
    congr 1
    funext x
    dsimp only [w]
    ring
  have hE : Integrable (fun x => w x*(z x-tangentTiltedMean μ w z)^2) μ := by
    rw [hb]
    convert hEnergy.div_const d using 1
    funext x
    dsimp only [w]
    ring
  have hInvPt : ∀ᵐ x ∂μ, (w x)⁻¹ ≤ d/lo := by
    filter_upwards [hwl,hwpos] with x hx hx₀
    exact ((inv_le_inv₀ hx₀ (div_pos hlo hd)).2 hx).trans_eq (inv_div _ _)
  have hInv : Integrable (fun x => (w x)⁻¹) μ := by
    refine (integrable_const (d/lo)).mono' hw.aemeasurable.inv.aestronglyMeasurable ?_
    filter_upwards [hInvPt,hwpos] with x h h₀
    rw [Real.norm_of_nonneg (inv_nonneg.mpr h₀.le)]
    exact h
  have hJ : (∫ x,(w x)⁻¹ ∂μ) ≤ d/lo := by
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using
      integral_mono_ae hInv (integrable_const (d/lo)) hInvPt
  have hRaw := (tangent_horizontal_energy μ w z (lo/d) hwpos hwl hw hInv hz hwz hz₂ hw1 hz₀ hE).1
  have hEq : (∫ x,w x*(z x-b)^2 ∂μ) = (∫ x,m x*(z x-b)^2 ∂μ)/d := by
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ (fun x => by dsimp only [w]; ring))
  rw [hb,hEq] at hRaw
  have hx : 0 ≤ ∫ x,(z x)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hE₀ : 0 ≤ ∫ x,m x*(z x-b)^2 ∂μ :=
    integral_nonneg_of_ae (hRange.mono (fun x h => mul_nonneg (hlo.le.trans h.1) (sq_nonneg _)))
  have h := hRaw.trans (mul_le_mul_of_nonneg_right hJ (div_nonneg hE₀ hd.le))
  have h' : lo^2/d*(∫ x,(z x)^2 ∂μ) ≤ ∫ x,m x*(z x-b)^2 ∂μ := by
    have he : (d/lo)*((∫ x,m x*(z x-b)^2 ∂μ)/d) = (∫ x,m x*(z x-b)^2 ∂μ)/lo := by
      field_simp [hd.ne',hlo.ne']
    rw [he] at h
    have hh := (le_div_iff₀ hlo).1 h
    convert hh using 1
    ring
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg lo) hd hdHi) hx).trans h'

/-- A vector of correlations changes the two principal squares by at
most its Euclidean norm, uniformly over the factor direction. -/
theorem finiteContrast_vector_correlation_coercivity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ρ y : H) (A r : ℝ) (hr : ‖ρ‖ ≤ r) :
    (1-r)/2*(A^2+‖y‖^2) ≤ A^2/2+A * ⟪ρ, y⟫+‖y‖^2/2 := by
  let c := ⟪ρ, y⟫
  change (1-r)/2*(A^2+‖y‖^2) ≤ A^2/2+A*c+‖y‖^2/2
  have hr₀ := (norm_nonneg ρ).trans hr
  have hi : |c| ≤ r*‖y‖ :=
    (abs_real_inner_le_norm ρ y).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  have hm : |A| * |c| ≤ r*(|A| * ‖y‖) :=
    (mul_le_mul_of_nonneg_left hi (abs_nonneg A)).trans_eq (by ring)
  have hmix : -(r*(|A| * ‖y‖)) ≤ A*c := by
    refine (neg_le_neg hm).trans ?_
    rw [← abs_mul]
    exact neg_abs_le _
  have hprod := mul_nonneg hr₀ (sq_nonneg (|A|-‖y‖))
  rw [sub_sq,sq_abs] at hprod
  nlinarith only [hprod,hmix]

/-- Replacing the centring shape in the price component of the
tangent flux has the stated quadratic cost in the fibre norm. -/
theorem finiteContrast_reference_projection_error_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m z r : Ω → ℝ) (hm : AEStronglyMeasurable m μ)
    (hz : MemLp z 2 μ) (hr : MemLp r 2 μ)
    {a hi : ℝ} (ha : 0 ≤ a) (hhi : 0 ≤ hi) (hmB : ∀ᵐ w ∂μ, |m w| ≤ hi) :
    let b := ∫ w,m w*z w ∂μ
    |(a/2)*b*(∫ w,m w*z w*r w ∂μ)| ≤ a*hi^2/2*lpNorm r 2 μ*(lpNorm z 2 μ)^2 := by
  intro b
  have hH (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
      |∫ w,f w*g w ∂μ| ≤ lpNorm f 2 μ*lpNorm g 2 μ := by
    have hpq := Real.HolderConjugate.two_two
    calc
      _ ≤ ∫ w,‖f w*g w‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ _ := by
        have h := integral_mul_norm_le_Lp_mul_Lq hpq
          (by simpa only [ENNReal.ofReal_ofNat] using hf) (by simpa only [ENNReal.ofReal_ofNat] using hg)
        rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
          lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
        simpa only [norm_mul,ENNReal.toReal_ofNat,Real.rpow_two,one_div] using h
  let f := m*z
  have hS : MemLp (hi • z) 2 μ := hz.const_smul hi
  have hPoint : ∀ᵐ w ∂μ, ‖f w‖ ≤ ‖(hi • z) w‖ := by
    filter_upwards [hmB] with w hw
    change ‖m w*z w‖ ≤ ‖hi*z w‖
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hhi]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  have hf : MemLp f 2 μ := hS.mono (hm.mul hz.aestronglyMeasurable) hPoint
  have hF : lpNorm f 2 μ ≤ hi*lpNorm z 2 μ := by
    have h : lpNorm f 2 μ ≤ lpNorm (hi • z) 2 μ := by
      rw [← toReal_eLpNorm,← toReal_eLpNorm]
      exact ENNReal.toReal_mono hS.eLpNorm_ne_top (eLpNorm_mono_ae hf.aestronglyMeasurable hPoint)
    simpa only [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hhi] using h
  have hb : |b| ≤ hi*lpNorm z 2 μ := by
    have hh := hH f (fun _ => 1) hf (memLp_const (1 : ℝ))
    simp only [mul_one] at hh
    rw [lpNorm_const (by norm_num) (by infer_instance : NeZero μ).out,
      show μ.real Set.univ = 1 by simp [Measure.real],Real.one_rpow,norm_one,one_mul,mul_one] at hh
    exact hh.trans hF
  have hB : |∫ w,m w*z w*r w ∂μ| ≤ hi*lpNorm z 2 μ*lpNorm r 2 μ :=
    (hH f r hf hr).trans (mul_le_mul_of_nonneg_right hF lpNorm_nonneg)
  rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg ha (by norm_num))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hB (abs_nonneg _)
    (mul_nonneg (div_nonneg ha (by norm_num)) (mul_nonneg hhi lpNorm_nonneg))).trans_eq ?_
  ring

/-- With the finite-contrast test law fixed, the vector-correlated
centred principal energy absorbs the exact reference projection error
when its coefficient uses at most half of the coercivity gap. -/
theorem finiteContrast_test_fibre_coercive_with_projection_error
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m z defect : Ω → ℝ) (Y ρ : Ω → H)
    (hMm : AEStronglyMeasurable m μ)
    (hm : Integrable m μ) (hz₁ : Integrable z μ) (hmz : Integrable (fun x => m x*z x) μ)
    (hz : MemLp z 2 μ) (hDefect : MemLp defect 2 μ)
    (hz₂ : Integrable (fun x => (z x)^2) μ) (hY₂ : Integrable (fun x => ‖Y x‖^2) μ)
    (hz₀ : (∫ x,z x ∂μ) = 0)
    {a η ρmax lo hi : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hρmax : ρmax ≤ 1) (hlo : 0 < lo)
    (hM : ∀ᵐ x ∂μ, m x ∈ Icc lo hi) (hρ : ∀ᵐ x ∂μ, ‖ρ x‖ ≤ ρmax) :
    let d := ∫ x,m x ∂μ
    let b := (∫ x,m x*z x ∂μ)/d
    let shape := fun x => Real.sqrt (a*m x)*(z x-b)
    let central := fun x => (shape x)^2/2+shape x*⟪ρ x, η • Y x⟫+(‖η • Y x‖)^2/2
    let gap := (1-ρmax)/2*min (a*(lo^2/hi)) (η^2)
    let correction := a/2*(∫ x,m x*z x ∂μ)*(∫ x,m x*z x*defect x ∂μ)
    Integrable (fun x => m x*(z x-b)^2) μ → Integrable central μ →
    a*hi^2/2*lpNorm defect 2 μ ≤ gap/2 →
    gap/2*((∫ x,(z x)^2 ∂μ)+(∫ x,‖Y x‖^2 ∂μ)) ≤ (∫ x,central x ∂μ)-correction := by
  intro d b shape central gap correction hE hCentral hSmall
  obtain ⟨x,hx⟩ := hM.exists
  have hhi : 0 < hi := hlo.trans_le (hx.1.trans hx.2)
  have hc : 0 ≤ (1-ρmax)/2 := by linarith
  have hGap : 0 ≤ gap := mul_nonneg hc (le_min (mul_nonneg ha (by positivity)) (sq_nonneg _))
  have hX := finiteContrast_test_fibre_horizontal_energy μ m z hm hz₁ hmz hz₂ hz₀ hlo hM hE
  let E₁ := ∫ x,(z x)^2 ∂μ
  let E₂ := ∫ x,‖Y x‖^2 ∂μ
  have hE₁ : 0 ≤ E₁ := integral_nonneg (fun _ => sq_nonneg _)
  have hE₂ : 0 ≤ E₂ := integral_nonneg (fun _ => sq_nonneg _)
  have hLo : gap*(E₁+E₂) ≤ ∫ x,central x ∂μ := by
    have hp : ∀ᵐ x ∂μ,
        (1-ρmax)/2*(a*(m x*(z x-b)^2)+η^2*‖Y x‖^2) ≤ central x := by
      filter_upwards [hM,hρ] with x hx hρx
      have he : (shape x)^2 = a*(m x*(z x-b)^2) := by
        dsimp only [shape]
        rw [mul_pow,Real.sq_sqrt (mul_nonneg ha (hlo.le.trans hx.1)),mul_assoc]
      have hy : (‖η • Y x‖)^2 = η^2*‖Y x‖^2 := by
        rw [norm_smul,Real.norm_of_nonneg hη,mul_pow]
      have h := finiteContrast_vector_correlation_coercivity (ρ x) (η • Y x) (shape x) ρmax hρx
      rw [← he,← hy]
      exact h
    have hi := integral_mono_ae (((hE.const_mul a).add (hY₂.const_mul (η^2))).const_mul _) hCentral hp
    change (∫ x,(1-ρmax)/2*(a*(m x*(z x-b)^2)+η^2*‖Y x‖^2) ∂μ) ≤ _ at hi
    rw [integral_const_mul,integral_add (hE.const_mul a) (hY₂.const_mul (η^2)),
      integral_const_mul,integral_const_mul] at hi
    refine le_trans ?_ hi
    dsimp only [gap]
    rw [mul_assoc,mul_add]
    apply mul_le_mul_of_nonneg_left _ hc
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hE₁).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hX ha)
    · exact mul_le_mul_of_nonneg_right (min_le_right _ _) hE₂
  have hErr := finiteContrast_reference_projection_error_bound μ m z defect hMm hz hDefect ha hhi.le
    (hM.mono (fun x h => by rw [abs_of_nonneg (hlo.le.trans h.1)]; exact h.2))
  have hZNorm : (lpNorm z 2 μ)^2 = E₁ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hz.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    rw [← one_div,← Real.sqrt_eq_rpow,Real.sq_sqrt hE₁]
  have hCorrection : correction ≤ gap/2*E₁ :=
    (le_abs_self correction).trans (hErr.trans (by
      rw [hZNorm]
      exact mul_le_mul_of_nonneg_right hSmall hE₁))
  have hRest : 0 ≤ gap/2*E₂ := mul_nonneg (by positivity) hE₂
  nlinarith only [hLo,hCorrection,hRest]

/-- A single test-weight admixture gives coercivity on all product
fibres of the prescribed contrast. The true horizontal projection
coefficient remains in the energy; only the test probability is mixed. -/
theorem exists_finiteContrast_uniform_test_fibre_coercivity
    {lo hi aMin aMax ηMin ρmax : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (haMin : 0 < aMin) (haMax : 0 ≤ aMax) (hηMin : 0 < ηMin) (hρmax : ρmax < 1) :
    let gap := (1-ρmax)/2*min (aMin*(lo^2/hi)) (ηMin^2)
    ∃ ε ∈ Ioc (0 : ℝ) (1/2),
      ∀ {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (μ : Measure Ω) (π θ m z : Ω → ℝ) (Y ρ : Ω → H) (a η : ℝ),
      Measurable π → Measurable θ → Integrable π μ → Integrable θ μ →
      (∀ᵐ w ∂μ, 0 ≤ π w) → (∀ᵐ w ∂μ, 0 < θ w) →
      ((∫ w,π w ∂μ) = 1) → ((∫ w,θ w ∂μ) = 1) →
      (∀ᵐ w ∂μ, m w ∈ Icc lo hi) →
      Integrable (fun w => m w*π w) μ → Integrable (fun w => m w*θ w) μ →
      ((∫ w,m w*π w ∂μ) = 1) → aMin ≤ a → a ≤ aMax → ηMin ≤ η →
      let P := fun w => (1-ε)*π w+ε*θ w
      let ν := μ.withDensity (fun w => ENNReal.ofReal (P w))
      let r := fun w => π w/P w-(∫ x,m x*P x ∂μ)⁻¹
      let d := ∫ w,m w ∂ν
      let D := ∫ w,m w*z w ∂ν
      let b := D/d
      let shape := fun w => Real.sqrt (a*m w)*(z w-b)
      let central := fun w => (shape w)^2/2+shape w*⟪ρ w, η • Y w⟫+(‖η • Y w‖)^2/2
      AEStronglyMeasurable m ν → Integrable m ν → Integrable z ν →
      Integrable (fun w => m w*z w) ν → MemLp z 2 ν →
      Integrable (fun w => (z w)^2) ν → Integrable (fun w => ‖Y w‖^2) ν →
      (∀ᵐ w ∂ν, ‖ρ w‖ ≤ ρmax) → ((∫ w,z w ∂ν) = 0) →
      Integrable (fun w => m w*(z w-b)^2) ν → Integrable central ν →
      gap/2*((∫ w,(z w)^2 ∂ν)+(∫ w,‖Y w‖^2 ∂ν)) ≤
        (∫ w,central w ∂ν)-a/2*D*(∫ w,m w*z w*r w ∂ν) := by
  intro gap
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  obtain ⟨ε,hε,hAbs⟩ := exists_finiteContrast_test_probability_absorption hlo
    (show 0 ≤ aMax*hi^2/2 by positivity) hgap
  refine ⟨ε,hε,?_⟩
  intro Ω H mΩ nH iH μ π θ m z Y ρ a η hπm hθm hπ hθ hπ₀ hθ₀ hπ₁ hθ₁ hM hmπ hmθ hmπ₁
    ha₀ ha₁ hη P ν r d D b shape central hmν hm hz₁ hmz hz hz₂ hY₂ hρ hz₀ hE hCentral
  obtain ⟨hProb,hr,hSmall⟩ := hAbs μ π θ m hπm hθm hπ hθ hπ₀ hθ₀ hπ₁ hθ₁ hM hmπ hmθ hmπ₁
  have : IsProbabilityMeasure ν := hProb
  have hContra : ∀ᵐ w ∂ν, m w ∈ Icc lo hi := (withDensity_absolutelyContinuous μ _).ae_le hM
  have ha := haMin.le.trans ha₀
  have hη₀ := hηMin.le.trans hη
  let gap' := (1-ρmax)/2*min (a*(lo^2/hi)) (η^2)
  have hGap : gap ≤ gap' := by
    dsimp only [gap,gap']
    exact mul_le_mul_of_nonneg_left
      (min_le_min (mul_le_mul_of_nonneg_right ha₀ (by positivity)) (pow_le_pow_left₀ hηMin.le hη 2))
      (by linarith)
  have hSmall' : a*hi^2/2*lpNorm r 2 ν ≤ gap'/2 := by
    refine (le_trans ?_ hSmall).trans (div_le_div_of_nonneg_right hGap (by norm_num))
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha₁ (sq_nonneg _)) (by norm_num)) lpNorm_nonneg
  have hCoerc := finiteContrast_test_fibre_coercive_with_projection_error ν m z r Y ρ hmν
    hm hz₁ hmz hz hr hz₂ hY₂ hz₀ ha hη₀ hρmax.le hlo hContra hρ hE hCentral hSmall'
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hGap (by norm_num))
    (add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _)))).trans hCoerc

end DufetelleMath.MathematicalFinance
