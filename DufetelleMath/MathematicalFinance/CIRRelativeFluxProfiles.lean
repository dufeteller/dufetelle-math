/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.BanachNormalizedNonlinearSource
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! First variations of the two analytic relative CIR profiles. -/

open Filter Metric Set
open scoped Ring Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {𝕜 A E : Type*} [RCLike 𝕜] [NormedCommRing A] [NormedAlgebra 𝕜 A]
    [CompleteSpace A] [Nontrivial A] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem analyticAt_inverse_of_linear_one_add (K : E →L[𝕜] A) :
    AnalyticAt 𝕜 (fun x => (1 + K x)⁻¹ʳ) 0 := by
  have h : AnalyticAt 𝕜 (fun z : A => (1+z)⁻¹ʳ) (K 0) := by
    rw [map_zero]
    exact analyticAt_inverse_one_add 𝕜 A
  exact h.comp (K.analyticAt 0)

private theorem hasFDerivAt_inverse_of_linear_one_add (K : E →L[𝕜] A) :
    HasFDerivAt (fun x => (1 + K x)⁻¹ʳ) (-K) 0 := by
  let I (x : E) := (1 + K x)⁻¹ʳ
  let I' := fderiv 𝕜 I 0
  have hI : HasFDerivAt I I' 0 := (analyticAt_inverse_of_linear_one_add K).differentiableAt.hasFDerivAt
  have hK : HasFDerivAt (fun x => 1 + K x) K 0 := K.hasFDerivAt.const_add 1
  have hunit : ∀ᶠ x in 𝓝 (0 : E), (1 + K x) * I x = 1 := by
    have hnear : ∀ᶠ x in 𝓝 (0 : E), ‖K x‖ < (1/2 : ℝ) :=
      (K.continuous.continuousAt (x := (0 : E))).norm.tendsto.eventually
        (Iio_mem_nhds (show ‖K 0‖ < (1/2 : ℝ) by simp))
    exact hnear.mono (fun x hx =>
      Ring.mul_inverse_cancel _ (isUnit_one_add_and_norm_inverse_le_of_half (K x) hx.le).1)
  have hconst : HasFDerivAt (fun x => (1 + K x) * I x) 0 0 :=
    (hasFDerivAt_const (𝕜 := 𝕜) (1 : A) (0 : E)).congr_of_eventuallyEq hunit
  have h := (hK.fun_mul hI).unique hconst
  have hI₀ : I 0 = 1 := by simp [I]
  have hEq : I' + K = 0 := by simpa only [map_zero, add_zero, hI₀, one_smul] using h
  rwa [eq_neg_of_add_eq_zero_left hEq] at hI

/-- The horizontal and covariance profiles with a fixed factor variance,
using the normalized price coefficients of the general nonlinear source. -/
noncomputable def cirRelativeFluxProfiles (U H P K : E →L[𝕜] A) (x : E) : A × A :=
  let coeff := normalizedPriceCoefficients (𝕂 := 𝕜) (1 : A) 1 ![H x, 0, P x, K x]
  ((1 + U x) * coeff.1, (1 + U x) * coeff.2)

/-- The first variations of the normalized CIR price and covariance
profiles give full and half quotient corrections, respectively. -/
theorem cirRelativeFluxProfiles_analytic_and_deriv (U H P K : E →L[𝕜] A) :
    AnalyticAt 𝕜 (cirRelativeFluxProfiles U H P K) 0 ∧
      HasFDerivAt (cirRelativeFluxProfiles U H P K)
        ((U + (H + P - K)).prod (U + (1/2 : 𝕜) • (H + P - K))) 0 := by
  have rootA := (binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one 𝕜 A (1/2) (by norm_num)).analyticAt
  have invRootA := (binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one 𝕜 A (-(1 : ℝ)/2)
    (by norm_num)).analyticAt
  obtain ⟨root₀, rootD⟩ := banachBinomialSeries_zero_and_hasFDerivAt 𝕜 A
    (1/2) (by norm_num)
  obtain ⟨invRoot₀, invRootD⟩ := banachBinomialSeries_zero_and_hasFDerivAt 𝕜 A
    (-(1 : ℝ)/2) (by norm_num)
  have mapHalf : (algebraMap ℝ 𝕜) (1/2) = 1/2 := by
    rw [map_div₀, map_one, map_ofNat]
  have mapNegHalf : (algebraMap ℝ 𝕜) (-(1 : ℝ)/2) = -(1/2) := by
    have h : (-(1 : ℝ)/2) = -(1/2) := neg_div ..
    rw [h, map_neg, mapHalf]
  rw [mapHalf] at rootD
  rw [mapNegHalf] at invRootD
  have hRoot (L : E →L[𝕜] A) : AnalyticAt 𝕜 (fun x => sqrtOneAdd (𝕂 := 𝕜) (L x)) 0 := by
    have h : AnalyticAt 𝕜 (sqrtOneAdd (𝕂 := 𝕜) : A → A) (L 0) := by
      rw [map_zero]
      exact rootA
    exact h.comp (L.analyticAt 0)
  have hInverseRoot : AnalyticAt 𝕜 (fun x => invSqrtOneAdd (𝕂 := 𝕜) (K x)) 0 := by
    have h : AnalyticAt 𝕜 (invSqrtOneAdd (𝕂 := 𝕜) : A → A) (K 0) := by
      rw [map_zero]
      exact invRootA
    exact h.comp (K.analyticAt 0)
  have ha (L : E →L[𝕜] A) : AnalyticAt 𝕜 (fun x => 1 + L x) 0 := analyticAt_const.add (L.analyticAt 0)
  have hPlus (L : E →L[𝕜] A) : HasFDerivAt (fun x => 1 + L x) L 0 := L.hasFDerivAt.const_add 1
  have hRootD (L : E →L[𝕜] A) :
      HasFDerivAt (fun x => sqrtOneAdd (𝕂 := 𝕜) (L x)) ((1/2 : 𝕜) • L) 0 := by
    have h : HasFDerivAt (sqrtOneAdd (𝕂 := 𝕜) : A → A)
        ((1/2 : 𝕜) • ContinuousLinearMap.id 𝕜 A) (L 0) := by
      rw [map_zero]
      exact rootD
    simpa only [Function.comp_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] using h.comp 0 L.hasFDerivAt
  have hInvRootD : HasFDerivAt (fun x => invSqrtOneAdd (𝕂 := 𝕜) (K x)) (-(1/2 : 𝕜) • K) 0 := by
    have h : HasFDerivAt (invSqrtOneAdd (𝕂 := 𝕜) : A → A)
        (-(1/2 : 𝕜) • ContinuousLinearMap.id 𝕜 A) (K 0) := by
      rw [map_zero]
      exact invRootD
    simpa only [Function.comp_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] using h.comp 0 K.hasFDerivAt
  have hS₀ : (sqrtOneAdd (𝕂 := 𝕜) (0 : A)) = 1 := root₀
  have hI₀ : (invSqrtOneAdd (𝕂 := 𝕜) (0 : A)) = 1 := invRoot₀
  have priceA := (ha U).mul (((ha H).mul (ha P)).mul (analyticAt_inverse_of_linear_one_add K))
  have covA := (ha U).mul (((hRoot H).mul (hRoot P)).mul hInverseRoot)
  have priceD := (hPlus U).fun_mul (((hPlus H).fun_mul (hPlus P)).fun_mul
    (hasFDerivAt_inverse_of_linear_one_add K))
  have covD := (hPlus U).fun_mul (((hRootD H).fun_mul (hRootD P)).fun_mul hInvRootD)
  have hProfiles : cirRelativeFluxProfiles U H P K = fun x =>
      ((1 + U x) * ((1+H x)*(1+P x)*(1+K x)⁻¹ʳ),
        (1 + U x) * (sqrtOneAdd (𝕂 := 𝕜) (H x)*sqrtOneAdd (𝕂 := 𝕜) (P x)*
          invSqrtOneAdd (𝕂 := 𝕜) (K x))) := by
    funext x
    simp [cirRelativeFluxProfiles, normalizedPriceCoefficients, hS₀]
  rw [hProfiles]
  refine ⟨priceA.prod covA, ?_⟩
  convert priceD.prodMk covD using 1
  simp only [map_zero, add_zero, mul_one, Ring.inverse_one, hS₀, hI₀, one_smul, sub_eq_add_neg]
  congr 1 <;> module

/-- Every real scalar evaluation recovers the physical relative
price and covariance factors with the positive square root. -/
theorem realAlgHom_cirRelativeFluxProfiles
    {A E : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [Nontrivial A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : A →ₐ[ℝ] ℝ) (U H P K : E →L[ℝ] A) (x : E)
    (hH : ‖H x‖ < 1) (hP : ‖P x‖ < 1) (hK : ‖K x‖ < 1) :
    let R := (1 + φ (H x)) * (1 + φ (P x)) / (1 + φ (K x))
    φ (cirRelativeFluxProfiles U H P K x).1 = (1 + φ (U x)) * R ∧
      φ (cirRelativeFluxProfiles U H P K x).2 = (1 + φ (U x)) * Real.sqrt R := by
  intro R
  have hPos (z : A) (hz : ‖z‖ < 1) : 0 < 1 + φ z := by
    have hb : |φ z| < 1 := (norm_algHom_apply_le φ z).trans_lt hz
    have h := (abs_lt.mp hb).1
    linarith only [h]
  have hpH := hPos (H x) hH
  have hpP := hPos (P x) hP
  have hpK := hPos (K x) hK
  have hkUnit : IsUnit (1 + K x) := by
    have hn : ‖-(K x)‖ < 1 := by rwa [norm_neg]
    have h := (Units.oneSub (-(K x)) hn).isUnit
    change IsUnit (1 - -(K x)) at h
    rwa [sub_neg_eq_add] at h
  have hInv : φ ((1 + K x)⁻¹ʳ) = (1 + φ (K x))⁻¹ := by
    have h := congrArg φ (Ring.mul_inverse_cancel _ hkUnit)
    simp only [map_mul, map_add, map_one] at h
    rw [← one_div]
    exact (eq_div_iff hpK.ne').2 (by rw [mul_comm]; exact h)
  have hRoot (z : A) (hz : ‖z‖ < 1) : φ (sqrtOneAdd (𝕂 := ℝ) z) = Real.sqrt (1+φ z) := by
    rw [sqrtOneAdd, realAlgHom_banachBinomialSeries_sum φ _ (by norm_num) z hz, Real.sqrt_eq_rpow]
  have hZero : sqrtOneAdd (𝕂 := ℝ) (0 : A) = 1 :=
    (banachBinomialSeries_zero_and_hasFDerivAt ℝ A (1/2) (by norm_num)).1
  have hInvRoot : φ (invSqrtOneAdd (𝕂 := ℝ) (K x)) = (Real.sqrt (1+φ (K x)))⁻¹ := by
    rw [invSqrtOneAdd, realAlgHom_banachBinomialSeries_sum φ _ (by norm_num) (K x) hK,
      show (-(1 : ℝ)/2) = -(1/2) from neg_div .., Real.rpow_neg hpK.le, Real.sqrt_eq_rpow]
  constructor
  · simp [cirRelativeFluxProfiles, normalizedPriceCoefficients, hInv, R, div_eq_mul_inv]
  · change φ ((1 + U x) * (1 * (sqrtOneAdd (H x) * sqrtOneAdd (0 : A) *
      sqrtOneAdd (P x) * invSqrtOneAdd (K x)))) = (1 + φ (U x)) * Real.sqrt R
    rw [hZero, mul_one, one_mul]
    simp only [map_add, map_one, map_mul, hRoot _ hH, hRoot _ hP, hInvRoot]
    rw [← Real.sqrt_mul hpH.le, ← div_eq_mul_inv, ← Real.sqrt_div (mul_nonneg hpH.le hpP.le)]

end DufetelleMath.MathematicalFinance.BanachLSV
