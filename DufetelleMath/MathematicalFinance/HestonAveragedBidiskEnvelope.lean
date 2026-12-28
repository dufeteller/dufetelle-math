/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.HestonAveragedBidiskPrice

/-! The averaged Heston bidisk price and its quantitative complex envelope. -/

open Filter MeasureTheory Metric Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- At the published volatility radius and correlation, the two
averaged price slices are holomorphic and the price modulus is below sixteen
whenever the variance and self-normalized score budgets hold. -/
theorem hestonAveragedBidiskPrice_analytic_and_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A₁ A₂ Z₁ Z₂ : Ω → ℝ} (hA₁ : Measurable A₁) (hA₂ : Measurable A₂)
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hPos₁ : ∀ᵐ w ∂μ, 0 < A₁ w) (hPos₂ : ∀ᵐ w ∂μ, 0 < A₂ w)
    (φ : ℝ × ℝ → ℂ) (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ (11/10 : ℝ))
    (hScore₁ : (∫⁻ w, ENNReal.ofReal (Real.exp ((Z₁ w)^2/(8*A₁ w))) ∂μ) ≤
      ENNReal.ofReal hestonDyadicScoreBound)
    (hScore₂ : (∫⁻ w, ENNReal.ofReal (Real.exp ((Z₂ w)^2/(8*A₂ w))) ∂μ) ≤
      ENNReal.ofReal hestonDyadicScoreBound)
    (hTime : (∫⁻ w, ENNReal.ofReal (Real.exp
      (3*hestonBidiskMomentRate*(1+4/25)^2*(A₁ w+A₂ w))) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((1/25 : ℝ)+2*(1/25 : ℝ)))) :
    let R := (4/25 : ℝ)
    let P (a b : ℂ) := ∫ w, hestonConditionalIncrementProductPayoff φ
      (-7/10) (A₁ w) (A₂ w) (Z₁ w) (Z₂ w) a b ∂μ
    (∀ b ∈ ball (1 : ℂ) R, AnalyticOnNhd ℂ (fun a => P a b) (ball 1 R)) ∧
    (∀ a ∈ ball (1 : ℂ) R, AnalyticOnNhd ℂ (fun b => P a b) (ball 1 R)) ∧
    ∀ a ∈ closedBall (1 : ℂ) R, ∀ b ∈ closedBall (1 : ℂ) R, ‖P a b‖ < 16 := by
  intro R P
  let ρ := (-7/10 : ℝ)
  let ℓ := hestonBidiskMomentRate
  let C := (11/10 : ℝ)*(1+R)^2/(1-2*R)
  let E (w : Ω) := hestonConditionalIncrementProductEnvelope R ρ (11/10)
    (A₁ w) (A₂ w) (Z₁ w) (Z₂ w)
  let G (w : Ω) := Real.exp
    (ℓ*ρ^2*((Z₁ w)^2/A₁ w+(Z₂ w)^2/A₂ w)+ℓ*(1+R)^2*(A₁ w+A₂ w))
  have hC : 0 ≤ C := by dsimp only [C,R]; norm_num
  have hE (w : Ω) : E w = C*G w := rfl
  have hE₀ (w : Ω) : 0 ≤ E w := (hE w).symm ▸ mul_nonneg hC (Real.exp_nonneg _)
  have hGMeas : Measurable G := by dsimp only [G]; fun_prop
  have hEMeas : Measurable E := by
    rw [show E = fun w => C*G w from funext hE]
    exact measurable_const.mul hGMeas
  have hGBound : (∫⁻ w, ENNReal.ofReal (G w) ∂μ)*ENNReal.ofReal C < 16 :=
    lintegral_hestonBidiskPathEnvelope_le hA₁ hA₂ hZ₁ hZ₂ hPos₁ hPos₂ hScore₁ hScore₂ hTime
  have hEBound : (∫⁻ w, ENNReal.ofReal (E w) ∂μ) < 16 := by
    simp_rw [hE,ENNReal.ofReal_mul hC]
    rw [lintegral_const_mul _ hGMeas.ennreal_ofReal,mul_comm]
    exact hGBound
  have hI : Integrable E μ := by
    have hTop := (hEBound.trans (by simp : (16 : ℝ≥0∞) < ∞)).ne
    have hInt := integrable_toReal_of_lintegral_ne_top hEMeas.ennreal_ofReal.aemeasurable hTop
    convert hInt using 1
    funext w
    exact (ENNReal.toReal_ofReal (hE₀ w)).symm
  have hAnalytic := separatelyAnalytic_hestonAveragedBidiskPrice
    (show 0 ≤ R by dsimp only [R]; norm_num) (show R < 1/2 by dsimp only [R]; norm_num)
    (show 0 < 1-ρ^2 by dsimp only [ρ]; norm_num) hA₁ hA₂ hZ₁ hZ₂ hPos₁ hPos₂ φ hφ hB hI
  refine ⟨hAnalytic.1,hAnalytic.2,fun a ha b hb => ?_⟩
  have hNorm : ‖P a b‖ ≤ ∫ w, E w ∂μ := by
    apply norm_integral_le_of_norm_le hI
    filter_upwards [hPos₁,hPos₂] with w hw₁ hw₂
    exact norm_hestonConditionalIncrementProductPayoff_le
      (show R < 1/2 by dsimp only [R]; norm_num) (show 0 < 1-ρ^2 by dsimp only [ρ]; norm_num) hw₁ hw₂
      (by simpa only [Metric.mem_closedBall,dist_eq_norm] using ha)
      (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hb) φ hB
  refine hNorm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 16)).mp ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hE₀),ENNReal.ofReal_ofNat]
  exact hEBound

end DufetelleMath.MathematicalFinance
