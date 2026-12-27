/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

/-! Gamma integration of stretched exponential Laplace bounds. -/

open Real MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- A square-root exponential envelope on the Laplace transform
implies integrability of every strictly negative moment, with an
explicit Gamma-function bound. -/
theorem inverse_moment_of_sqrt_laplace_envelope {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hPos : ∀ᵐ ω ∂μ, 0 < Y ω) {p c C : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hLap : ∀ s > 0, (∫ ω, Real.exp (-(Y ω*s)) ∂μ) ≤ C*Real.exp (-c*Real.sqrt s)) :
    Integrable (fun ω => (1/Y ω)^p) μ ∧
      Real.Gamma p * (∫ ω, (1/Y ω)^p ∂μ) ≤ C*(c^(-2*p)*2*Real.Gamma (2*p)) := by
  let σ : Measure ℝ := volume.restrict (Ioi 0)
  let F := fun (s : ℝ) (ω : Ω) => s^(p-1)*Real.exp (-(Y ω*s))
  let G := fun s : ℝ => s^(p-1)*Real.exp (-c*Real.sqrt s)
  have hFM : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hG : Integrable G σ := by
    have hg := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1/2) (s := p-1)
      (by linarith only [hp]) (by norm_num) hc
    change IntegrableOn G (Ioi 0) volume
    simpa only [G,Real.sqrt_eq_rpow] using hg
  have hS (s : ℝ) (hs : 0 < s) : Integrable (F s) μ := by
    refine (integrable_const (s^(p-1))).mono' (hFM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hPos] with ω hw
    have he : Real.exp (-(Y ω*s)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hw.le hs.le))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hs.le _) he
  have hF (s : ℝ) (hs : 0 < s) : (∫ ω, F s ω ∂μ) ≤ C*G s := by
    dsimp only [F,G]
    rw [integral_const_mul,← mul_assoc,mul_comm C (s^(p-1)),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLap s hs) (Real.rpow_nonneg hs.le _)
  have hP : Integrable (Function.uncurry F) (σ.prod μ) := by
    apply (integrable_prod_iff hFM.aestronglyMeasurable).mpr
    refine ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hS s hs
    · apply (hG.const_mul C).mono' (hFM.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      change ‖∫ ω, ‖F s ω‖ ∂μ‖ ≤ C*G s
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hN : (∫ ω, ‖F s ω‖ ∂μ) = ∫ ω, F s ω ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun ω => Real.norm_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
      rw [hN]
      exact hF s hs
  have hΓ := Real.Gamma_pos_of_pos hp
  have hEq : (fun ω => ∫ s, F s ω ∂σ) =ᵐ[μ] fun ω => Real.Gamma p*(1/Y ω)^p := by
    filter_upwards [hPos] with ω hw
    exact (Real.integral_rpow_mul_exp_neg_mul_Ioi hp hw).trans (mul_comm _ _)
  have hMoment : Integrable (fun ω => (1/Y ω)^p) μ := by
    have h := (hP.integral_prod_right.congr hEq).const_mul (Real.Gamma p)⁻¹
    simpa only [← mul_assoc,inv_mul_cancel₀ hΓ.ne',one_mul] using h
  refine ⟨hMoment,?_⟩
  have hBound : (∫ s, ∫ ω, F s ω ∂μ ∂σ) ≤ C*(∫ s, G s ∂σ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hP.integral_prod_left (hG.const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hF s hs
  rw [integral_integral_swap hP,integral_congr_ae hEq,integral_const_mul] at hBound
  have he : (∫ s, G s ∂σ) = c^(-2*p)*2*Real.Gamma (2*p) := by
    change (∫ s in Ioi 0, s^(p-1)*Real.exp (-c*Real.sqrt s)) = _
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 1/2) (by linarith only [hp]) hc]
    rw [show -(p-1+1)/(1/2) = -2*p by ring,
      show (1:ℝ)/(1/2) = 2 by norm_num,show (p-1+1)/(1/2) = 2*p by ring]
  simpa only [he] using hBound

end DufetelleMath.Probability
