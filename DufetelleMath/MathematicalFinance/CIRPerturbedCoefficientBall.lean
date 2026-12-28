/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorDirections
import DufetelleMath.MathematicalFinance.CIRJointDirectionProduct
import DufetelleMath.MathematicalFinance.PerturbedCIRUpperBoundary

/-! A coefficient ball with uniform Feller, variance and correlation margins. -/

open Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

/-- Scalar margins for all time horizons and horizontal derivative orders. -/
structure IsCIRPerturbedCoefficientBall (κ θ ξ r δ : ℝ) : Prop where
  kappa_pos : 0 < κ
  xi_pos : 0 < ξ
  radius_pos : 0 < δ
  radius_le_half : δ ≤ 1/2
  correlation_lt : r + δ < 1
  intercept_pos : 0 < κ*θ - δ
  feller_margin : ξ^2*(1+δ)^2 + (2*κ*θ-ξ^2)/2 ≤ 2*(κ*θ-δ)
  strict_feller : ξ^2*(1+δ)^2 < 2*(κ*θ-δ)

/-- Pointwise physical coefficients, with the variance bounds valid even when
the variance perturbation depends on the price. -/
structure IsCIRPerturbedCoefficientPoint (κ θ ξ r δ y eb es ev eρ ρ₀ : ℝ) : Prop where
  drift_lower : κ*θ - δ - (κ+δ)*y ≤ κ*(θ-y) + (1+y)*eb
  drift_upper : κ*(θ-y) + (1+y)*eb ≤ κ*θ + δ*(1+y)
  volatility_multiplier : 1-δ ≤ 1+es ∧ 1+es ≤ 1+δ
  diffusion_lower : ξ^2*(1-δ)^2*y ≤ (ξ*Real.sqrt y*(1+es))^2
  diffusion_upper : (ξ*Real.sqrt y*(1+es))^2 ≤ ξ^2*(1+δ)^2*y
  variance_multiplier : 1-δ ≤ 1+ev ∧ 1+ev ≤ 1+δ
  variance_lower : (1-δ)*y ≤ y*(1+ev)
  variance_upper : y*(1+ev) ≤ (1+δ)*y
  variance_min : (1-δ)*min 1 y ≤ y*(1+ev)
  variance_growth : y*(1+ev) ≤ (1+δ)*(1+y)
  correlation : |ρ₀ + eρ| ≤ r+δ
  correlation_lt : |ρ₀ + eρ| < 1

/-- A common radius in the gamma parametrization. The reference correlation
may vary freely inside the given absolute bound. -/
theorem exists_cirPerturbedCoefficientBall {ν rate ξ r : ℝ} (hν : 1 < ν)
    (hr : 0 < rate) (hξ : 0 < ξ) (hrho : r < 1) :
    ∃ δ : ℝ, IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ := by
  let κ := ξ^2*rate/2
  let θ := ν/rate
  have hκ : 0 < κ := by unfold κ; positivity
  have hf : ξ^2 < 2*κ*θ := by
    have he : 2*κ*θ = ξ^2*ν := by
      unfold κ θ
      field_simp
    rw [he]
    exact lt_mul_of_one_lt_right (pow_pos hξ 2) hν
  obtain ⟨ε,hε,hhalf,hA,_,hm,_⟩ := exists_perturbedCIR_feller_budget hκ hf
  let δ := min ε ((1-r)/2)
  have hp : 0 < δ := lt_min hε (half_pos (sub_pos.mpr hrho))
  have hδε : δ ≤ ε := min_le_left _ _
  have hδr : δ ≤ (1-r)/2 := min_le_right _ _
  have hpow : (1+δ)^2 ≤ (1+ε)^2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hδε) 2
  have hmargin : ξ^2*(1+δ)^2 + (2*κ*θ-ξ^2)/2 ≤ 2*(κ*θ-δ) :=
    (add_le_add (mul_le_mul_of_nonneg_left hpow (sq_nonneg ξ)) le_rfl).trans
      (hm.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hδε _) zero_le_two))
  exact ⟨δ,hκ,hξ,hp,hδε.trans hhalf,by linarith only [hδr,hrho],
    hA.trans_le (sub_le_sub_left hδε _),hmargin,
    (lt_add_of_pos_right _ (half_pos (sub_pos.mpr hf))).trans_le hmargin⟩

variable {κ θ ξ r δ y eb es ev eρ ρ₀ : ℝ}

theorem IsCIRPerturbedCoefficientBall.multiplier_pos
    (h : IsCIRPerturbedCoefficientBall κ θ ξ r δ) : 0 < 1-δ := by
  linarith only [h.radius_le_half]

/-- The interval of inverse-power exponents is nonempty throughout the ball. -/
theorem IsCIRPerturbedCoefficientBall.exponent_pos
    (h : IsCIRPerturbedCoefficientBall κ θ ξ r δ) :
    0 < 2*(κ*θ-δ)/(ξ^2*(1+δ)^2) - 1 := by
  have hξ := h.xi_pos
  have hδ := h.radius_pos
  exact sub_pos.mpr ((one_lt_div (by positivity)).mpr h.strict_feller)

/-- The coefficient comparisons use only scalar bounds on the four perturbations. -/
theorem IsCIRPerturbedCoefficientBall.point
    (h : IsCIRPerturbedCoefficientBall κ θ ξ r δ) (hy : 0 ≤ y)
    (hb : |eb| ≤ δ) (hs : |es| ≤ δ) (hv : |ev| ≤ δ) (he : |eρ| ≤ δ) (hρ : |ρ₀| ≤ r) :
    IsCIRPerturbedCoefficientPoint κ θ ξ r δ y eb es ev eρ ρ₀ := by
  have hδ := h.radius_pos
  have hlo := h.multiplier_pos
  have mult (u : ℝ) (hu : |u| ≤ δ) : 1-δ ≤ 1+u ∧ 1+u ≤ 1+δ := by
    rw [sub_eq_add_neg]
    exact ⟨add_le_add le_rfl (abs_le.mp hu).1, add_le_add le_rfl (abs_le.mp hu).2⟩
  have hms := mult es hs
  have hmv := mult ev hv
  have hd : (ξ*Real.sqrt y*(1+es))^2 = ξ^2*(1+es)^2*y := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hy, mul_right_comm]
  have hv₀ := (mul_le_mul_of_nonneg_right hmv.1 hy).trans_eq (mul_comm _ _)
  have hv₁ := (mul_comm y (1+ev)).le.trans (mul_le_mul_of_nonneg_right hmv.2 hy)
  have hcor := (abs_add_le ρ₀ eρ).trans (add_le_add hρ he)
  refine ⟨?_,perturbedCIR_drift_upper h.kappa_pos.le hy hb,hms,?_,?_,hmv,hv₀,hv₁,
    (mul_le_mul_of_nonneg_left (min_le_right 1 y) hlo.le).trans hv₀,
    hv₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)),
    hcor,hcor.trans_lt h.correlation_lt⟩
  · have hb' := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (show 0 ≤ 1+y by positivity)
    linarith only [hb']
  · rw [hd]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlo.le hms.1 2) (sq_nonneg ξ)) hy
  · rw [hd]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hlo.le.trans hms.1) hms.2 2) (sq_nonneg ξ)) hy

/-- Every admissible inverse power gives the generator bound for the actual
perturbed drift and squared diffusion. -/
theorem IsCIRPerturbedCoefficientBall.inversePower
    (h : IsCIRPerturbedCoefficientBall κ θ ξ r δ)
    (hc : IsCIRPerturbedCoefficientPoint κ θ ξ r δ y eb es ev eρ ρ₀)
    (hy : 0 < y) {p : ℝ} (hp : 0 < p) (hpr : p < 2*(κ*θ-δ)/(ξ^2*(1+δ)^2) - 1) :
    (κ*(θ-y)+(1+y)*eb)*deriv (fun z : ℝ => z^(-p)) y +
      (ξ*Real.sqrt y*(1+es))^2/2*deriv (deriv (fun z : ℝ => z^(-p))) y ≤ p*(κ+δ)*y^(-p) := by
  have hξ := h.xi_pos
  have hδ := h.radius_pos
  exact cirBoundary_inversePower_generator_le hy hp hc.drift_lower hc.diffusion_upper
    ((lt_div_iff₀ (by positivity)).mp (lt_sub_iff_add_lt.mp hpr)).le

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {s : ℕ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirJointVarianceDirections T s : Type)
local notation "C" => (cirFactorDirections T × V × V)

noncomputable local instance cirPerturbedDirectionNorm : Norm C := inferInstance

/-- The norm on the perturbations controls the four coefficient values and
the Euler derivative of relative volatility, including the zero extension. -/
theorem cirPerturbedDirection_bounds (u : C) (t : Θ) (x y : ℝ) :
    |cirFactorDirectionB u.1 t y| ≤ ‖u‖ ∧
    |cirFactorDirectionE u.1 t y| ≤ ‖u‖ ∧
    |cirJointVarianceValue u.2.1 t (x,y)| ≤ ‖u‖ ∧
    |cirJointVarianceValue u.2.2 t (x,y)| ≤ ‖u‖ ∧
    |y * deriv (cirFactorDirectionE u.1 t) y| ≤ ‖u‖ := by
  have hf (i : Fin 3) : |u.1.val (i,t,y)| ≤ ‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero u.1.val _).trans (norm_fst_le u)
  have hj (v : V) (hv : ‖v‖ ≤ ‖u.2‖) : |cirJointVarianceValue v t (x,y)| ≤ ‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact (cirJointVarianceValue_bound v t _).trans (hv.trans (norm_snd_le u))
  rw [← cirFactorDirectionD_eq]
  exact ⟨hf 1,hf 0,hj _ (norm_fst_le u.2),hj _ (norm_snd_le u.2),hf 2⟩

/-- The same radius controls the horizontal derivatives required for the flux jets. -/
theorem cirPerturbedDirection_price_bounds (u : C) (t : Θ) (x y : ℝ)
    (hy : 0 < y) (k : ℕ) (hk : k ≤ s+1) :
    ‖iteratedDeriv k (fun z => cirJointVarianceValue u.2.1 t (z,y)) x‖ ≤ ‖u‖ ∧
    ‖iteratedDeriv k (fun z => cirJointVarianceValue u.2.2 t (z,y)) x‖ ≤ ‖u‖ :=
  ⟨(cirJointVarianceValue_price_bound u.2.1 k hk t x y hy).trans
      ((norm_fst_le u.2).trans (norm_snd_le u)),
    (cirJointVarianceValue_price_bound u.2.2 k hk t x y hy).trans
      ((norm_snd_le u.2).trans (norm_snd_le u))⟩

/-- The scalar radius applies on the full product of normed direction spaces.
The reference correlation is evaluated at the current time and price. -/
theorem IsCIRPerturbedCoefficientBall.coefficients
    (h : IsCIRPerturbedCoefficientBall κ θ ξ r δ) (u : C) (hu : ‖u‖ ≤ δ)
    (t : Θ) (x y : ℝ) (hy : 0 ≤ y) (hρ : |ρ₀| ≤ r) :
    IsCIRPerturbedCoefficientPoint κ θ ξ r δ y
      (cirFactorDirectionB u.1 t y) (cirFactorDirectionE u.1 t y)
      (cirJointVarianceValue u.2.1 t (x,y)) (cirJointVarianceValue u.2.2 t (x,y)) ρ₀ := by
  obtain ⟨hb,hs,hv,he,_⟩ := cirPerturbedDirection_bounds u t x y
  exact h.point hy (hb.trans hu) (hs.trans hu) (hv.trans hu) (he.trans hu) hρ

end DufetelleMath.MathematicalFinance
