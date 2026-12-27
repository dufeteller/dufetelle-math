/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPositiveParameters
import DufetelleMath.MathematicalFinance.CIRPerturbedDirectionRead
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Vertical regularity of the volatility, log variance and correlation
in the positive-factor profile. -/

open MeasureTheory Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

open LSV.PositiveFactor.Scaffold

variable {κ θ ξ r δ M y : ℝ} {f : ℝ → ℝ}

theorem cirPositiveLocalLipschitz (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    PositiveLocalLipschitz f := by
  intro l u hl _
  have sub : Icc l u ⊆ Ioi 0 := fun _ hz => hl.trans_le hz.1
  exact (hf.mono sub).exists_lipschitzOnWith (by simp) (convex_Icc l u) isCompact_Icc

theorem cirPerturbedVerticalSmooth {T : ℝ} {n : ℕ} (e : cirJointVarianceDirections T n)
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    ContDiffOn ℝ ∞ (fun y => cirJointVarianceValue e t (x,y)) (Ioi 0) :=
  (cirJointVarianceValue_smooth e t).comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => hy)

private theorem section_deriv (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hy : 0 < y) :
    HasDerivAt f (deriv f y) y :=
  ((hf.contDiffAt (Ioi_mem_nhds hy)).differentiableAt (by simp)).hasDerivAt

variable (h : IsCIRPerturbedCoefficientBall κ θ ξ r δ) (hM : 0 ≤ M)

include h hM in
theorem IsCIRPerturbedCoefficientBall.volatilityDerivative
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hy : 0 < y) (hd : |y * deriv f y| ≤ δ) :
    |y * deriv (fun z => ξ*(1+f z)) y| ≤ (1+ξ*δ+2*M)*(1+y) := by
  rw [(((section_deriv hf hy).const_add 1).const_mul ξ).deriv,mul_left_comm y ξ,
    abs_mul,abs_of_pos h.xi_pos]
  have h₁ := mul_le_mul_of_nonneg_left hd h.xi_pos.le
  have h₂ := mul_nonneg h.xi_pos.le h.radius_pos.le
  exact h₁.trans ((show ξ*δ ≤ 1+ξ*δ+2*M by linarith).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hy.le)))

include h hM in
theorem IsCIRPerturbedCoefficientBall.correlationDerivative (u : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hy : 0 < y) (hd : |deriv f y| ≤ M) :
    |y * deriv (fun z => u+f z) y| ≤ (1+ξ*δ+2*M)*(1+y) := by
  rw [((section_deriv hf hy).const_add u).deriv,abs_mul,abs_of_pos hy,mul_comm y]
  have h₁ := mul_nonneg h.xi_pos.le h.radius_pos.le
  exact mul_le_mul (hd.trans (by linarith only [hM,h₁])) (le_add_of_nonneg_left zero_le_one)
    hy.le (by linarith only [hM,h₁])

include h hM in
theorem IsCIRPerturbedCoefficientBall.logVarianceDerivative
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hy : 0 < y)
    (hv : |f y| ≤ δ) (hd : |deriv f y| ≤ M) :
    |y * deriv (fun z => Real.log (z*(1+f z))) y| ≤ (1+ξ*δ+2*M)*(1+y) := by
  have hl : 1/2 ≤ 1+f y := by linarith only [h.radius_le_half,(abs_le.mp hv).1]
  have hp : 0 < 1+f y := by linarith only [hl]
  have hg := ((hasDerivAt_id' y).mul ((section_deriv hf hy).const_add 1)).log
    (mul_pos hy hp).ne'
  simp only [Pi.mul_apply] at hg
  have he : y * deriv (fun z => Real.log (z*(1+f z))) y = 1 + y*deriv f y/(1+f y) := by
    rw [hg.deriv]
    field_simp
  have hb : |y*deriv f y/(1+f y)| ≤ 2*M*y := by
    rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos hy,div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left hd hy.le).trans (by
      linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hM hy.le)])
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_one]
  have hx := mul_nonneg h.xi_pos.le h.radius_pos.le
  linarith only [hb,hM,hx,mul_nonneg hx hy.le,hy]

end DufetelleMath.MathematicalFinance
