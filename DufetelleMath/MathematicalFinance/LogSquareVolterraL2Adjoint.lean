/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LogSquareVolterraAdjoint
import Foundations.Analysis.BackwardVolterraIntegrable
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! The backward rate adjoint for square-integrable sources. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

namespace LogSquareVolterraData

variable (d : LogSquareVolterraData)

/-- Pair a bounded time shock with an integrable time field. -/
noncomputable def timeIntegralPairing {l : ℝ → ℝ} (hl : Integrable l d.timeMeasure) :
    TimeLinf d.T →L[ℝ] ℝ := by
  let ν := d.timeMeasure
  have hI (h : TimeLinf d.T) : Integrable (fun t => h t*l t) ν := by
    apply (hl.abs.const_mul ‖h‖).mono' ((Lp.aestronglyMeasurable h).mul hl.aestronglyMeasurable)
    filter_upwards [ae_norm_le_norm_LpTop ν h] with t ht
    change ‖h t*l t‖ ≤ ‖h‖*|l t|
    rw [norm_mul,Real.norm_eq_abs (l t)]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  let L : TimeLinf d.T →ₗ[ℝ] ℝ := {
    toFun := fun h => ∫ t, h t*l t ∂ν
    map_add' := by
      intro f g
      change (∫ t, (f+g) t*l t ∂ν) = (∫ t, f t*l t ∂ν)+(∫ t, g t*l t ∂ν)
      rw [← integral_add (hI f) (hI g)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f g] with t ht
      rw [ht,Pi.add_apply,add_mul]
    map_smul' := by
      intro a f
      change (∫ t, (a • f) t*l t ∂ν) = a*(∫ t, f t*l t ∂ν)
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul a f] with t ht
      rw [ht,Pi.smul_apply,smul_eq_mul,mul_assoc]
  }
  refine L.mkContinuous (∫ t, |l t| ∂ν) fun h => ?_
  have hB : ∀ᵐ t ∂ν, ‖h t*l t‖ ≤ ‖h‖*|l t| := by
    filter_upwards [ae_norm_le_norm_LpTop ν h] with t ht
    rw [norm_mul,Real.norm_eq_abs (l t)]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  calc
    ‖L h‖ ≤ ∫ t, ‖h t*l t‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖h‖*|l t| ∂ν := integral_mono_ae (hI h).norm (hl.abs.const_mul _) hB
    _ = _ := by rw [integral_const_mul,mul_comm]

theorem timeIntegralPairing_apply {l : ℝ → ℝ} (hl : Integrable l d.timeMeasure) (h : TimeLinf d.T) :
    d.timeIntegralPairing hl h = ∫ t, h t*l t ∂d.timeMeasure := rfl

/-- A square-integrable source has a unique square-integrable backward
adjoint of the actual Volterra Jacobian. The source may be unbounded. -/
theorem exists_jacobianLp_L2_backward_adjoint {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    {l : ℝ → ℝ} (hl : MemLp l 2 d.timeMeasure) :
    ∃ adj : ℝ → ℝ, MemLp adj 2 d.timeMeasure ∧
      (∀ᵐ t ∂d.timeMeasure,
        d.rateFactor b₀ t*adj t + (∫ r in t..d.T, b₀ r*d.linearKernel b₀ t r*adj r) = l t) ∧
      (∀ h : TimeLinf d.T, (∫ t, d.jacobianLp b hb h t * adj t ∂d.timeMeasure) =
        ∫ t, h t*l t ∂d.timeMeasure) ∧
      (∀ v : ℝ → ℝ, MemLp v 2 d.timeMeasure →
        (∀ᵐ t ∂d.timeMeasure,
          d.rateFactor b₀ t*v t + (∫ r in t..d.T, b₀ r*d.linearKernel b₀ t r*v r) = l t) →
        v =ᵐ[d.timeMeasure] adj) := by
  let ν := d.timeMeasure
  obtain ⟨f,hf,he⟩ := d.exists_measurable_rateFactor_eq hb₀
  have hLower (t : ℝ) (ht : t ∈ Icc 0 d.T) : d.mLower ≤ f t := by
    rw [he ht]
    exact (d.rateFactor_mem hb₀ (fun r hr =>
      ⟨d.bLower_pos.le.trans (hBand r hr).1,(hBand r hr).2⟩) ht).1
  let K := d.normalizedJacobianKernel b₀ f hb₀ hf hBand hLower
  let F := d.rateFactorLp b
  let D := mulLpTop ν F
  have hF : (F : ℝ → ℝ) =ᵐ[ν] f := by
    filter_upwards [d.rateFactorLp_ae_eq hRep,ae_restrict_mem measurableSet_Ioc] with t ht hI
    exact ht.trans (he ⟨hI.1.le,hI.2⟩).symm
  have hpF : MemLp f ∞ ν := (Lp.memLp F).ae_eq hF
  have hInv : MemLp (fun t => (f t)⁻¹) ∞ ν := by
    refine MemLp.of_bound hf.inv.aestronglyMeasurable d.mLower⁻¹ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hl := hLower t ⟨ht.1.le,ht.2⟩
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (d.mLower_pos.le.trans hl))]
    exact (inv_le_inv₀ (d.mLower_pos.trans_le hl) d.mLower_pos).mpr hl
  have hSuffix (v : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioc 0 d.T) :
      (∫ r in t..d.T, K.kernel (t,r)*(f r*v r)) =
        ∫ r in t..d.T, b₀ r*d.linearKernel b₀ t r*v r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht.2] at hr
    have hfr := (d.mLower_pos.trans_le (hLower r ⟨ht.1.le.trans hr.1,hr.2⟩)).ne'
    change (b₀ r/f r)*d.linearKernel b₀ t r*(f r*v r) = _
    field_simp [hfr]
  obtain ⟨c,hBal,hUnique⟩ := K.exists_backward_solution_of_integrable d.T_nonneg
    (hl.integrable one_le_two)
  let X := fun t => l t+c t
  let adj := fun t => X t/f t
  have hX : MemLp X 2 ν := hl.add ((Lp.memLp c).mono_exponent le_top)
  have hAdj : MemLp adj 2 ν := by
    simpa only [adj,div_eq_mul_inv,mul_comm] using
      (hInv.fun_mul hX : MemLp (fun t => (f t)⁻¹*X t) 2 ν)
  have heX : (fun t => f t*adj t) =ᵐ[ν] X := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change f t*(X t/f t) = X t
    field_simp [(d.mLower_pos.trans_le (hLower t ⟨ht.1.le,ht.2⟩)).ne']
  have hBack (v : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioc 0 d.T)
      (hEq : (fun r => f r*v r) =ᵐ[ν] X) :
      (∫ r in t..d.T, b₀ r*d.linearKernel b₀ t r*v r) =
        ∫ r in t..d.T, K.kernel (t,r)*X r := by
    rw [← hSuffix v ht,intervalIntegral.integral_of_le ht.2,intervalIntegral.integral_of_le ht.2]
    apply integral_congr_ae
    filter_upwards [hEq.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left ht.1.le) le_rfl))]
      with r hr
    rw [hr]
  refine ⟨adj,hAdj,?_,?_,?_⟩
  · filter_upwards [hBal,heX,ae_restrict_mem measurableSet_Ioc] with t h₁ h₂ ht
    rw [← he ⟨ht.1.le,ht.2⟩,h₂,hBack adj ht heX]
    exact h₁
  · intro h
    let Ah := K.operator d.T_nonneg h
    have hJ : d.jacobianLp b hb = D*(1+K.operator d.T_nonneg) :=
      d.jacobianLp_eq_normalized hb hRep hb₀ hf hBand hLower he
    have hPair : (∫ t, d.jacobianLp b hb h t*adj t ∂ν) = ∫ t, (h t+Ah t)*X t ∂ν := by
      rw [hJ]
      apply integral_congr_ae
      have hm := mulLpTop_ae ν F (h+Ah)
      filter_upwards [hm,Lp.coeFn_add h Ah,hF,heX] with t hM hA hFt hXt
      change D (h+Ah) t*adj t = _
      rw [show D (h+Ah) t = F t*(h+Ah) t from hM,hA,Pi.add_apply,hFt,← hXt]
      ring
    have hInt (a : TimeLinf d.T) : Integrable (fun t => a t*X t) ν :=
      ((Lp.memLp a).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).integrable_mul hX
    let Y := fun t => ∫ r in t..d.T, K.kernel (t,r)*X r
    have hY : MemLp Y ∞ ν := K.memLp_top_backward_integrable (hX.integrable one_le_two)
    have hIY : Integrable (fun t => h t*Y t) ν :=
      ((Lp.memLp h).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).integrable_mul (hY.mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top))
    rw [hPair]
    simp_rw [add_mul]
    rw [integral_add (hInt h) (hInt Ah),K.integral_operator_mul_eq_backward_integrable d.T_nonneg h
      (hX.integrable one_le_two)]
    change (∫ t, h t*X t ∂ν)+(∫ t, h t*Y t ∂ν) = _
    rw [← integral_add (hInt h) hIY]
    apply integral_congr_ae
    filter_upwards [hBal] with t ht
    rw [← mul_add,show X t+Y t = l t from ht]
  · intro v hv hV
    let V := fun t => f t*v t
    have hV₂ : MemLp V 2 ν := hpF.fun_mul hv
    have hV' : ∀ᵐ t ∂ν, V t+(∫ r in t..d.T, K.kernel (t,r)*V r) = l t := by
      filter_upwards [hV,ae_restrict_mem measurableSet_Ioc] with t ht hI
      have hS := hSuffix v hI
      change f t*v t+(∫ r in t..d.T, K.kernel (t,r)*(f r*v r)) = l t
      rw [hS,he ⟨hI.1.le,hI.2⟩]
      exact ht
    have hVX := hUnique V (hV₂.integrable one_le_two) hV'
    filter_upwards [hVX,ae_restrict_mem measurableSet_Ioc] with t hVt ht
    change f t*v t = X t at hVt
    exact (eq_div_iff (d.mLower_pos.trans_le (hLower t ⟨ht.1.le,ht.2⟩)).ne').2
      (by rw [mul_comm]; exact hVt)

/-- A leverage-space derivative represented by an (L^2) source
becomes the backward adjoint pairing after local market calibration. -/
theorem exists_calibrated_L2_price_adjoint {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (P : TimeLinf d.T → ℝ) {l : ℝ → ℝ} (hl : MemLp l 2 d.timeMeasure)
    (hP : HasFDerivAt P (d.timeIntegralPairing (hl.integrable one_le_two)) b) :
    ∃ (calibrate : TimeLinf d.T → TimeLinf d.T) (adj : ℝ → ℝ) (hAdj : MemLp adj 2 d.timeMeasure),
      calibrate (d.marketRateLp b) = b ∧
      (∀ᶠ g in 𝓝 (d.marketRateLp b), d.marketRateLp (calibrate g) = g ∧
        ∀ᵐ t ∂d.timeMeasure, 0 < calibrate g t) ∧
      (∀ᵐ t ∂d.timeMeasure,
        d.rateFactor b₀ t*adj t + (∫ r in t..d.T, b₀ r*d.linearKernel b₀ t r*adj r) = l t) ∧
      HasFDerivAt (P ∘ calibrate) (d.timeIntegralPairing (hAdj.integrable one_le_two))
        (d.marketRateLp b) := by
  obtain ⟨adj,hAdj,hEq,hPair,_⟩ := d.exists_jacobianLp_L2_backward_adjoint hb hRep hb₀ hBand hl
  obtain ⟨calibrate,L,hCal,_,hdCal,_,hBal⟩ := d.exists_analytic_marketRateLp_localInverse hb hRep hb₀ hBand
  have hp' : HasFDerivAt P (d.timeIntegralPairing (hl.integrable one_le_two))
      (calibrate (d.marketRateLp b)) := hCal.symm ▸ hP
  have hdRate : HasFDerivAt d.marketRateLp (d.jacobianLp b hb) (calibrate (d.marketRateLp b)) :=
    hCal.symm ▸ (d.analyticAnd_hasStrictFDerivAt_marketRateLp b hb).2.hasFDerivAt
  have hJL : (d.jacobianLp b hb).comp L = ContinuousLinearMap.id ℝ (TimeLinf d.T) := by
    apply (hdRate.comp _ hdCal.hasFDerivAt).unique
    exact (hasFDerivAt_id (d.marketRateLp b)).congr_of_eventuallyEq (hBal.mono fun _ h => h.1)
  refine ⟨calibrate,adj,hAdj,hCal,hBal,hEq,(hp'.comp _ hdCal.hasFDerivAt).congr_fderiv ?_⟩
  apply ContinuousLinearMap.ext
  intro h
  have hId : d.jacobianLp b hb (L h) = h :=
    congrArg (fun U : TimeLinf d.T →L[ℝ] TimeLinf d.T => U h) hJL
  change d.timeIntegralPairing (hl.integrable one_le_two) (L h) =
    d.timeIntegralPairing (hAdj.integrable one_le_two) h
  rw [timeIntegralPairing_apply,timeIntegralPairing_apply,← hPair (L h),hId]

/-- Regard an essentially bounded leverage shock as an (L^2) time
class on the finite horizon. -/
noncomputable def timeL2Inclusion : TimeLinf d.T →ₗ[ℝ] Lp ℝ 2 d.timeMeasure where
  toFun := fun f => ((Lp.memLp f).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).toLp f
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [((Lp.memLp (f+g)).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).coeFn_toLp,
      ((Lp.memLp f).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).coeFn_toLp,
      ((Lp.memLp g).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).coeFn_toLp,Lp.coeFn_add f g,
      Lp.coeFn_add (((Lp.memLp f).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).toLp f)
        (((Lp.memLp g).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).toLp g)]
      with t h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply]
  map_smul' := by
    intro c f
    apply Lp.ext
    filter_upwards [((Lp.memLp (c • f)).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).coeFn_toLp,
      ((Lp.memLp f).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).coeFn_toLp,Lp.coeFn_smul c f,
      Lp.coeFn_smul c (((Lp.memLp f).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).toLp f)]
      with t h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply,h₁,h₂,h₃,h₄,Pi.smul_apply]

theorem timeL2Inclusion_ae (f : TimeLinf d.T) :
    (d.timeL2Inclusion f : ℝ → ℝ) =ᵐ[d.timeMeasure] f :=
  ((Lp.memLp f).mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)).coeFn_toLp

/-- A leverage differential controlled by the (L^2) norm has a
square-integrable representing field with the expected norm bound. -/
theorem exists_L2_source_of_timeL2_bound (L : TimeLinf d.T →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hL : ∀ h, ‖L h‖ ≤ C*‖d.timeL2Inclusion h‖) :
    ∃ l : Lp ℝ 2 d.timeMeasure, ‖l‖ ≤ C ∧
      ∀ h : TimeLinf d.T, L h = ∫ t, h t*l t ∂d.timeMeasure := by
  let J := d.timeL2Inclusion
  have hJ : Function.Injective J := by
    intro f g he
    apply Lp.ext
    exact (d.timeL2Inclusion_ae f).symm.trans ((by rw [show J f = J g from he] :
      (J f : ℝ → ℝ) =ᵐ[d.timeMeasure] J g).trans (d.timeL2Inclusion_ae g))
  let e := LinearEquiv.ofInjective J hJ
  let L₀ : LinearMap.range J →ₗ[ℝ] ℝ := L.toLinearMap.comp e.symm.toLinearMap
  have hL₀ (y : LinearMap.range J) : ‖L₀ y‖ ≤ C*‖y‖ := by
    obtain ⟨x,rfl⟩ := e.surjective y
    change ‖L (e.symm (e x))‖ ≤ C*‖(e x : Lp ℝ 2 d.timeMeasure)‖
    rw [e.symm_apply_apply]
    exact hL x
  let L₁ := L₀.mkContinuous C hL₀
  obtain ⟨L₂,hExt,hNorm⟩ := exists_extension_norm_eq (LinearMap.range J) L₁
  let l := (InnerProductSpace.toDual ℝ (Lp ℝ 2 d.timeMeasure)).symm L₂
  have hNl : ‖l‖ ≤ C := by
    rw [show ‖l‖ = ‖L₂‖ from (InnerProductSpace.toDual ℝ (Lp ℝ 2 d.timeMeasure)).symm.norm_map L₂,hNorm]
    exact ContinuousLinearMap.opNorm_le_bound _ hC hL₀
  refine ⟨l,hNl,?_⟩
  intro h
  have he : L₂ (J h) = L h := by
    have hz := hExt (e h)
    change L₂ (J h) = L (e.symm (e h)) at hz
    simpa only [e.symm_apply_apply] using hz
  have hR : ⟪l,J h⟫_ℝ = L₂ (J h) := InnerProductSpace.toDual_symm_apply
  rw [← he,← hR,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [d.timeL2Inclusion_ae h] with t ht
  rw [show J h t = h t from ht,real_inner_comm,Real.inner_apply]

/-- An (L^2)-bounded derivative of a payoff in leverage coordinates
has a backward (L^2) adjoint in calibrated rate coordinates. -/
theorem exists_calibrated_payoff_L2_adjoint_of_derivative_bound {b : TimeLinf d.T}
    (hb : ∀ᵐ t ∂d.timeMeasure, d.bLower ≤ b t)
    {b₀ : ℝ → ℝ} (hRep : (b : ℝ → ℝ) =ᵐ[d.timeMeasure] b₀) (hb₀ : Measurable b₀)
    (hBand : ∀ t ∈ Icc 0 d.T, b₀ t ∈ Icc d.bLower d.bUpper)
    (P : TimeLinf d.T → ℝ) (L : TimeLinf d.T →L[ℝ] ℝ) (hP : HasFDerivAt P L b)
    {C : ℝ} (hC : 0 ≤ C) (hL : ∀ h, ‖L h‖ ≤ C*‖d.timeL2Inclusion h‖) :
    ∃ (l : Lp ℝ 2 d.timeMeasure) (calibrate : TimeLinf d.T → TimeLinf d.T)
      (adj : ℝ → ℝ) (hAdj : MemLp adj 2 d.timeMeasure),
      ‖l‖ ≤ C ∧
      (∀ h : TimeLinf d.T, L h = ∫ t, h t*l t ∂d.timeMeasure) ∧
      calibrate (d.marketRateLp b) = b ∧
      (∀ᶠ g in 𝓝 (d.marketRateLp b), d.marketRateLp (calibrate g) = g ∧
        ∀ᵐ t ∂d.timeMeasure, 0 < calibrate g t) ∧
      (∀ᵐ t ∂d.timeMeasure,
        d.rateFactor b₀ t*adj t + (∫ r in t..d.T, b₀ r*d.linearKernel b₀ t r*adj r) = l t) ∧
      HasFDerivAt (P ∘ calibrate) (d.timeIntegralPairing (hAdj.integrable one_le_two))
        (d.marketRateLp b) := by
  obtain ⟨l,hlBound,hPair⟩ := d.exists_L2_source_of_timeL2_bound L hC hL
  have hL' : L = d.timeIntegralPairing ((Lp.memLp l).integrable one_le_two) :=
    ContinuousLinearMap.ext fun h => hPair h
  obtain ⟨cal,adj,hAdj,hCal,hBal,hEq,hd⟩ := d.exists_calibrated_L2_price_adjoint
    hb hRep hb₀ hBand P (Lp.memLp l) (hL' ▸ hP)
  exact ⟨l,cal,adj,hAdj,hlBound,hPair,hCal,hBal,hEq,hd⟩

end LogSquareVolterraData
end DufetelleMath.MathematicalFinance
