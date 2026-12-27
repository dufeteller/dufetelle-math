/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformFactorBarrier
import DufetelleMath.MathematicalFinance.CIRPerturbedCoefficientBall
import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorRates

/-! A single sequence of smooth barriers for the entire coefficient ball. -/

open Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate ξ r δ : ℝ}

private theorem varying_drift {κ θ y b : ℝ} (hκ : 0 < κ) (hy : 0 ≤ y) (hb : |b| ≤ δ) :
    κ*θ - δ - (κ+δ)*y ≤ κ*(θ-y) + (1+y)*b ∧
    κ*(θ-y) + (1+y)*b ≤ κ*θ + δ + (κ+δ)*y := by
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  have hp : 0 ≤ 1+y := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hp]
  · linarith only [mul_le_mul_of_nonneg_left hu hp,mul_nonneg hκ.le hy]

private theorem varying_variance {y s : ℝ} (hy : 0 ≤ y) (hs : |s| ≤ δ) :
    0 ≤ ξ^2*y*(1+s)^2/2 ∧ ξ^2*y*(1+s)^2/2 ≤ ξ^2*(1+δ)^2/2*y := by
  have h : |1+s| ≤ 1+δ := (abs_add_le ..).trans (by rw [abs_one]; exact add_le_add le_rfl hs)
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg ξ) hy)]

/-- Neither the derivative order nor the choice of direction enters the barrier bound. -/
theorem IsCIRPerturbedCoefficientBall.barrier
    (h : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ) (hr : 0 < rate) :
    ∃ (C : ℝ) (f : ℕ → ℝ → ℝ), 0 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧
        (∀ y : ℝ, 0 ≤ y → 0 ≤ f n y ∧ f n y ≤ 1) ∧
        (∀ {T : ℝ} {k : ℕ}
          (e : cirFactorDirections T × cirJointVarianceDirections T k × cirJointVarianceDirections T k),
          ‖e‖ ≤ δ → ∀ (t : Icc (0 : ℝ) T) (y : ℝ), 0 ≤ y →
          cirPerturbedFactorDrift ν rate ξ (cirFactorDirectionB e.1) t y * deriv (f n) y +
          cirPerturbedFactorVariance ξ (cirFactorDirectionE e.1) t y / 2 * deriv (deriv (f n)) y ≤
            C/((n:ℝ)+1)) ∧ 1 ≤ f n 0) ∧
      ∀ y : ℝ, 0 < y → Tendsto (fun n => f n y) atTop (𝓝 0) := by
  let κ := ξ^2*rate/2
  let θ := ν/rate
  have hf : ξ^2*(1+δ)^2/2 ≤ κ*θ-δ := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by rw [mul_comm _ 2]; exact h.strict_feller.le)
  obtain ⟨C,f,hC,H,hlim⟩ := exists_uniformFactorBarrier (κ*θ+δ) (by positivity) hf
    (add_nonneg h.kappa_pos.le h.radius_pos.le)
  refine ⟨C,f,hC,fun n => ⟨(H n).1,(H n).2.1,(H n).2.2.1,?_,(H n).2.2.2.2⟩,hlim⟩
  intro T k e he t y hy
  have hdir := cirPerturbedDirection_bounds e t 0 y
  have hd := varying_drift (θ := θ) h.kappa_pos hy (hdir.1.trans he)
  have hv := varying_variance (ξ := ξ) hy (hdir.2.1.trans he)
  have heq : ξ^2/2*(ν-rate*y) = κ*(θ-y) := by
    unfold κ θ
    field_simp
  unfold cirPerturbedFactorDrift cirPerturbedFactorVariance
  rw [heq]
  exact (H n).2.2.2.1 _ _ _ hy hd.1 hd.2 hv.1 hv.2

end DufetelleMath.MathematicalFinance
