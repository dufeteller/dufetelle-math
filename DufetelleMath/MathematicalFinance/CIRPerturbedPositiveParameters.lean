/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedCoefficientBall
import LSV.PositiveFactor.Scaffold.PositiveContract

/-! Parameters of the positive-factor profile for the full perturbation ball.
The vertical derivative bound affects only the regularity constant. -/

open MeasureTheory Set
set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open LSV.PositiveFactor.Scaffold

variable {κ θ ξ r δ M : ℝ} (h : IsCIRPerturbedCoefficientBall κ θ ξ r δ)
    (hr : 0 ≤ r) (hM : 0 ≤ M)

noncomputable def IsCIRPerturbedCoefficientBall.positiveParameters
    (h : IsCIRPerturbedCoefficientBall κ θ ξ r δ) (hr : 0 ≤ r) (hM : 0 ≤ M) :
    PositiveParameters where
  A := κ*θ - δ
  B := κ + δ
  Cmu := κ*θ + δ + (κ+δ)
  sMinus := ξ*(1-δ)
  sPlus := ξ*(1+δ)
  cv := 1-δ
  Cv := 1+δ
  gamma := 1
  omega := 0
  mv := 1
  mMinus := 0
  lambda := 0
  d := 1
  L := 1 + ξ*δ + 2*M
  rhoStar := r + δ
  A_pos := h.intercept_pos
  B_nonneg := add_nonneg h.kappa_pos.le h.radius_pos.le
  Cmu_nonneg := by linarith only [h.intercept_pos,h.radius_pos,h.kappa_pos]
  sMinus_pos := mul_pos h.xi_pos h.multiplier_pos
  sMinus_le_sPlus := mul_le_mul_of_nonneg_left (by linarith only [h.radius_pos]) h.xi_pos.le
  cv_pos := h.multiplier_pos
  Cv_pos := add_pos zero_lt_one h.radius_pos
  gamma_nonneg := zero_le_one
  omega_nonneg := le_rfl
  mv_nonneg := zero_le_one
  mMinus_nonneg := le_rfl
  lambda_nonneg := le_rfl
  d_nonneg := zero_le_one
  L_nonneg := add_nonneg (add_nonneg zero_le_one (mul_nonneg h.xi_pos.le h.radius_pos.le))
    (mul_nonneg (by norm_num) hM)
  rhoStar_nonneg := add_nonneg hr h.radius_pos.le
  rhoStar_lt_one := h.correlation_lt
  threshold := by
    have hs : 0 < ξ*(1+δ) := mul_pos h.xi_pos (add_pos zero_lt_one h.radius_pos)
    rw [add_zero,max_self,lt_div_iff₀ (sq_pos_of_pos hs),one_mul,mul_pow]
    exact h.strict_feller

include h in
theorem IsCIRPerturbedCoefficientBall.drift_bounds {b y : ℝ} (hy : 0 ≤ y) (hb : |b| ≤ δ) :
    κ*θ-δ-(κ+δ)*y ≤ κ*(θ-y)+(1+y)*b ∧
    |κ*(θ-y)+(1+y)*b| ≤ (κ*θ+δ+(κ+δ))*(1+y) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  have hp : 0 ≤ 1+y := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hl hp
  have h₂ := mul_le_mul_of_nonneg_left hu hp
  have hθ : 0 ≤ κ*θ := by linarith only [h.intercept_pos,h.radius_pos]
  refine ⟨by linarith only [h₁],abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [h₁,h₂,hθ,h.kappa_pos,h.radius_pos,mul_nonneg hθ hy,
      mul_nonneg h.kappa_pos.le hy,mul_nonneg h.radius_pos.le hy]

include h hr hM in
theorem IsCIRPerturbedCoefficientBall.profileThreshold :
    1 < (h.positiveParameters hr hM).nu ∧
    (h.positiveParameters hr hM).nu ≤ 2*κ*θ/ξ^2 := by
  refine ⟨(h.positiveParameters hr hM).nu_gt_one,?_⟩
  change 2*(κ*θ-δ)/(ξ*(1+δ))^2 ≤ _
  rw [mul_pow]
  exact div_le_div₀ (by linarith only [h.radius_pos,h.intercept_pos])
    (by linarith only [h.radius_pos, h.intercept_pos]) (sq_pos_of_pos h.xi_pos)
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right h.radius_pos.le)))

end DufetelleMath.MathematicalFinance
