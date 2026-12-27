/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryEnergyBudgets

/-! Uniform coefficient and rank-one budgets as the variance tends to zero. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The physical covariance coefficient and its price derivative inherit
the square-root variance scale from the bounded correlation profile. -/
theorem cirStationaryCovariance_relativeBound
    {ν rate a ξ R : ℝ} (ρ : ℝ → ℝ) (hρ : Differentiable ℝ ρ)
    (hb : ∀ x, |ρ x|+|deriv ρ x| ≤ R) (x : ℝ) :
    let c (z : ℝ) := ρ z * Real.sqrt a * ξ * Real.sqrt (rate/ν)
    |c x|+|deriv c x| ≤ (R * |ξ| * Real.sqrt (rate/ν))*Real.sqrt a := by
  intro c
  have hc : deriv c x = deriv ρ x*Real.sqrt a*ξ*Real.sqrt (rate/ν) := by
    exact (((hρ x).hasDerivAt.mul_const _).mul_const _).mul_const _ |>.deriv
  rw [show c x = ρ x*Real.sqrt a*ξ*Real.sqrt (rate/ν) from rfl, hc]
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ = (|ρ x|+|deriv ρ x|)*(|ξ| * Real.sqrt (rate/ν)*Real.sqrt a) := by ring
    _ ≤ R*(|ξ| * Real.sqrt (rate/ν)*Real.sqrt a) := mul_le_mul_of_nonneg_right (hb x) (by positivity)
    _ = _ := by ring

/-- The affine drift and its price derivative both carry the full variance. -/
theorem cirStationaryDrift_relativeBound {a R : ℝ} (ha : 0 ≤ a)
    (p : ℝ → ℝ) (hp : Differentiable ℝ p) (hb : ∀ x, |1+p x|+|deriv p x| ≤ R) (x : ℝ) :
    let D (z : ℝ) := a*(1+p z)/2
    |D x|+|deriv D x| ≤ (R/2)*a := by
  intro D
  have hd : deriv D x = a*deriv p x/2 :=
    (((hp x).hasDerivAt.const_add 1).const_mul a).div_const 2 |>.deriv
  rw [show D x = a*(1+p x)/2 from rfl, hd]
  simp only [abs_div, abs_mul, abs_of_nonneg ha, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ = (a/2)*(|1+p x|+|deriv p x|) := by ring
    _ ≤ (a/2)*R := mul_le_mul_of_nonneg_left (hb x) (by positivity)
    _ = _ := by ring

/-- The affine rank-one Young remainder is uniformly bounded when its
gradient fraction scales with the positive variance. -/
theorem cirStationaryRankYoung_uniform {ν a x D C : ℝ}
    (hν : 1 < ν) (ha : 0 < a) (ha₁ : a ≤ 1) (hx : 0 < x) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    let B := (ν/2)*C*Real.sqrt a
    let Q := D*a+B
    (B*Real.sqrt (ν/(ν-1))+Q)^2*(1+1/ν)/(4*(a*(x/4))) ≤
      ((ν/2)*C*(Real.sqrt (ν/(ν-1))+1)+D)^2*(1+1/ν)/x := by
  intro B Q
  let K := (ν/2)*C*(Real.sqrt (ν/(ν-1))+1)+D
  have haSq : a ≤ Real.sqrt a := (Real.le_sqrt ha.le ha.le).mpr (by
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr ha₁)])
  have h₁ : B*Real.sqrt (ν/(ν-1))+Q ≤ K*Real.sqrt a := by
    have h := mul_le_mul_of_nonneg_left haSq hD
    dsimp [B, Q, K]
    linarith only [h]
  have h₂ := pow_le_pow_left₀ (show 0 ≤ B*Real.sqrt (ν/(ν-1))+Q by dsimp [B,Q]; positivity) h₁ 2
  rw [mul_pow, Real.sq_sqrt ha.le] at h₂
  have hh : 0 ≤ 1+1/ν := by positivity
  rw [show 4*(a*(x/4)) = a*x by ring]
  refine div_le_iff₀ (mul_pos ha hx) |>.mpr ?_
  have hCancel : K^2*(1+1/ν)/x*(a*x) = K^2*a*(1+1/ν) := by
    field_simp [hx.ne']
  rw [hCancel]
  exact mul_le_mul_of_nonneg_right h₂ hh

end DufetelleMath.MathematicalFinance
