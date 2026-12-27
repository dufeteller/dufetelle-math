/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Algebraic estimates for real powers and the CIR moment bounds. -/
set_option autoImplicit false
namespace LSV.HestonPreparation

-- B2: difference of the regularized and target CIR generators on a convex test.
theorem cir_diffusion_comparison (ξ ε y v : ℝ)
    (hy : 0 < y) (he : 0 < ε) (hv : 0 ≤ v) :
    (ξ^2*y^2/(y+ε))/2*v ≤ (ξ^2*y)/2*v := by
  have hyε : 0 < y+ε := add_pos hy he
  have h : ξ^2*y^2/(y+ε) ≤ ξ^2*y := by
    apply (div_le_iff₀ hyε).2
    nlinarith only [mul_nonneg (sq_nonneg ξ) (mul_nonneg hy.le he.le)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by norm_num)) hv

-- D4 v0.8: exact nonsingular defect in physical variance.
theorem physical_variance_defect_identity (ξ ε y : ℝ)
    (hy : 0 < y) (he : 0 < ε) :
    ξ^2*y-ξ^2*y^2/(y+ε)=ξ^2*ε*y/(y+ε) := by
  field_simp [(add_pos hy he).ne']
  <;> ring

theorem physical_variance_defect_bound (ξ ε y : ℝ)
    (hy : 0 < y) (he : 0 < ε) :
    0 ≤ ξ^2*y-ξ^2*y^2/(y+ε) ∧
      ξ^2*y-ξ^2*y^2/(y+ε) ≤ ξ^2*ε := by
  rw [physical_variance_defect_identity ξ ε y hy he]
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ (add_pos hy he)).2
  nlinarith only [mul_nonneg (sq_nonneg ξ) (sq_nonneg ε)]

-- B2: quotient derivative, after the scalar numerator/denominator derivatives.
theorem laplace_riccati_quotient (κ ξ n q : ℝ) (hq : 0 < q) :
    ((-κ*n)*q-n*(ξ^2*n/2))/q^2 =
      -κ*(n/q)-ξ^2/2*(n/q)^2 := by
  field_simp [hq.ne']
  <;> ring

-- B2: substitute ν ξ²/2 = κθ and the Riccati identities.
-- The factor on both sides is Φ, which need not be divided out.
theorem laplace_backward_algebra (κ θ ξ ν D y Φ : ℝ)
    (hν : ν*ξ^2/2 = κ*θ) :
    (-ν*ξ^2*D/2+y*(κ*D+ξ^2*D^2/2))*Φ =
      κ*(θ-y)*(-D*Φ)+ξ^2*y/2*(D^2*Φ) := by
  have h : ν*ξ^2*D/2 = κ*θ*D := by
    calc
      _ = (ν*ξ^2/2)*D := by ring
      _ = _ := by rw [hν]
  rw [show -ν*ξ^2*D/2 = -(ν*ξ^2*D/2) by ring, h]
  ring

-- B5: one elementary interpolation inequality, reused in both defects.
theorem regularization_fraction_le_rpow (x α : ℝ)
    (hx : 0 < x) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    x/(1+x) ≤ x^α := by
  have hd : 0 < 1+x := by linarith
  by_cases h : x ≤ 1
  · have h₁ : x/(1+x) ≤ x := (div_le_iff₀ hd).2 (by nlinarith [sq_nonneg x])
    have h₂ : x ≤ x^α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hx h hα1
    exact h₁.trans h₂
  · have h₁ : x/(1+x) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    have h₂ : 1 ≤ x^α := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hα
    exact h₁.trans h₂

theorem regularization_ratio_identity (ε y : ℝ) (hy : 0 < y) (he : 0 < ε) :
    ε/(y*(y+ε)) = (ε/y)/(1+ε/y)/y := by
  have hsum : y+ε ≠ 0 := (add_pos hy he).ne'
  have hsum' : 1+ε/y ≠ 0 := (show 0 < 1+ε/y by positivity).ne'
  field_simp [hy.ne', hsum, hsum']
  <;> ring

theorem regularization_defect_power_bound (ε y α : ℝ)
    (hy : 0 < y) (he : 0 < ε) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ε/(y*(y+ε)) ≤ (ε/y)^α/y := by
  rw [regularization_ratio_identity ε y hy he]
  exact div_le_div_of_nonneg_right
    (regularization_fraction_le_rpow (ε/y) α (div_pos he hy) hα hα1) hy.le

-- C1: generic exp-linear envelope from a Gaussian at a fixed ε.
theorem linear_gaussian_exponent (c z d : ℝ) (hd : 0 < d) :
    c*z ≤ d*z^2+c^2/(4*d) := by
  have h : 0 ≤ (2*d*z-c)^2 := sq_nonneg _
  have hd4 : 0 < 4*d := by positivity
  have hh : (c*z-d*z^2)*(4*d) ≤ c^2 := by
    nlinarith only [h]
  have hb := (le_div_iff₀ hd4).2 hh
  linarith

end LSV.HestonPreparation
