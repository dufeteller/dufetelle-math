/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarginalLaplaceStopped
import DufetelleMath.MathematicalFinance.CIRShapeFourInverseMoment

/-! Published shape-four CIR inverse moment from its stopped affine marginal tests. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open LSV.HestonPreparation

/-- The published CIR parameters give a shape-four marginal with the
stated scale and noncentrality. -/
theorem cirPhi_hestonShapeFour_eq {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    cirPhi 2 (1/5) 4 z t (1/25) =
      cirShapeFourLaplace ((1/100)*(1-Real.exp (-2*t))) ((1/25)*Real.exp (-2*t)) z := by
  have hC : cirC 2 (1/5) t = (1/100)*(1-Real.exp (-2*t)) := by unfold cirC; ring
  have hQ : 0 < 1+(1/100)*(1-Real.exp (-2*t))*z := by
    have he : Real.exp (-2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    positivity
  rw [cirPhi_kernel _ _ _ _ _ _ (by norm_num) hz ht,hC]
  unfold laplaceKernel cirShapeFourLaplace
  rw [Real.rpow_neg hQ.le]
  let c := (1/100 : ℝ)*(1-Real.exp (-2*t))
  let m := (1/25 : ℝ)*Real.exp (-2*t)
  change ((1+c*z)^4)⁻¹*Real.exp (-(m*z/(1+c*z))) = Real.exp (-m*(z/(1+c*z)))/(1+c*z)^4
  rw [show -(m*z/(1+c*z)) = -m*(z/(1+c*z)) by ring,div_eq_mul_inv,mul_comm]
  simp only [div_eq_mul_inv]
  rw [Real.rpow_ofNat]

/-- From the stopped affine tests for the actual factor, its marginal
inverse first moment is finite and bounded by 50 at the published parameters. -/
theorem integral_hestonFactor_inv_le_fifty_of_stopped_tests
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    (Y : Icc (0 : ℝ) T → Ω → ℝ) (hY : StronglyAdapted ℱ Y)
    (hPos : ∀ᵐ w ∂μ, ∀ t, 0 < Y t w)
    (hInit : ∀ᵐ w ∂μ, Y ⟨0,le_rfl,hT⟩ w = 1/25)
    (σ : ℕ → Ω → Icc (0 : ℝ) T)
    (hExh : ∀ᵐ w ∂μ, ∃ N : ℕ, ∀ n ≥ N, (σ n w).val = T)
    (hTests : ∀ z > 0, ∀ n, Martingale (fun t w =>
      let r := min t (σ n w)
      cirPhi 2 (1/5) 4 z (T-r.val) (Y r w)) ℱ μ) :
    let tT : Icc (0 : ℝ) T := ⟨T,hT,le_rfl⟩
    Integrable (fun w => (Y tT w)⁻¹) μ ∧ (∫ w, (Y tT w)⁻¹ ∂μ) ≤ 50 := by
  intro tT
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  have hYT : Measurable (Y tT) := ((hY tT).mono (ℱ.le tT)).measurable
  have hYTpos : ∀ᵐ w ∂μ, 0 < Y tT w := hPos.mono fun _ hw => hw tT
  refine integral_hestonFactor_inv_le_fifty_of_affineLaplace hYT hYTpos hT (fun z hz => ?_)
  have h := condExp_cirMarginalLaplace_of_stopped_tests hT (κ := 2) (ξ := 1/5) (ν := 4)
    (by norm_num) (by norm_num) hz.le Y hY (hPos.mono fun _ hw t => (hw t).le)
    σ hExh (hTests z hz) t₀
  have hi : Integrable (fun w => Real.exp (-(Y tT w*z))) μ := by
    refine (integrable_const (1 : ℝ)).mono' ((Real.continuous_exp.measurable.comp
      ((hYT.mul_const z).neg)).aestronglyMeasurable) ?_
    filter_upwards [hYTpos] with w hw
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hw.le hz.le))
  have hEq : (fun w => μ[(fun v => Real.exp (-(Y tT v*z))) | ℱ t₀] w) =ᵐ[μ]
      fun _ => cirPhi 2 (1/5) 4 z T (1/25) := by
    simp_rw [mul_comm (Y tT _) z]
    have hStart : (fun w => cirPhi 2 (1/5) 4 z (T-t₀.val) (Y t₀ w)) =ᵐ[μ]
        fun _ => cirPhi 2 (1/5) 4 z T (1/25) := by
      filter_upwards [hInit] with w hw
      simp only [t₀,sub_zero,hw]
    simpa only [neg_mul] using h.trans hStart
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _),
    ← integral_condExp (ℱ.le t₀),integral_congr_ae hEq,integral_const,probReal_univ,one_smul,
    cirPhi_hestonShapeFour_eq hT hz.le]

end DufetelleMath.MathematicalFinance
