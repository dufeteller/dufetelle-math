/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Algebra of the logarithmic CIR generator and its inverse-moment estimates. -/
set_option autoImplicit false
open MeasureTheory Set
namespace LSV.HestonPreparation

noncomputable def etaSq (ξ ε y : ℝ) : ℝ := ξ^2 / (y+ε)
noncomputable def logDrift (κ θ ξ ε y : ℝ) : ℝ :=
  κ*θ/y - κ - etaSq ξ ε y/2

-- B1: use with g' = y*f' and g'' = y*f' + y^2*f''.
theorem factor_generator_chain (κ θ ξ ε y u v : ℝ) (hy : 0 < y) :
    logDrift κ θ ξ ε y * (y*u) + etaSq ξ ε y/2 * (y*u+y^2*v) =
      κ*(θ-y)*u + etaSq ξ ε y/2*y^2*v := by
  unfold logDrift
  field_simp [hy.ne']
  <;> ring

-- B1 / F1: physical drift at the target, epsilon = 0.
theorem physical_drift (κ θ ξ y : ℝ) (hy : 0 < y) :
    y*((κ*θ-ξ^2/2)/y-κ)+y*(ξ^2/y)/2 = κ*(θ-y) := by
  field_simp [hy.ne']
  <;> ring

theorem physical_covariance (ξ y : ℝ) (hy : 0 < y) :
    y^2*(ξ^2/y) = ξ^2*y := by
  field_simp [hy.ne']
  <;> ring

-- B5: generator applied to epsilon/y; first and second derivatives supplied.
theorem inverse_defect_generator (κ θ ξ ε y : ℝ) (hy : 0 < y)
    (he : 0 < ε) :
    κ*(θ-y)*(-ε/y^2) + (ξ^2*y^2/(y+ε))/2*(2*ε/y^3) =
      -κ*θ*ε/y^2+κ*ε/y+ξ^2*ε/(y*(y+ε)) := by
  have hye : y+ε ≠ 0 := (add_pos hy he).ne'
  field_simp [hy.ne', hye]
  <;> ring

theorem variance_defect (ξ ε y : ℝ) (hy : 0 < y) (he : 0 < ε) :
    ξ^2/y - etaSq ξ ε y = ξ^2*ε/(y*(y+ε)) := by
  unfold etaSq
  have hye : y+ε ≠ 0 := (add_pos hy he).ne'
  field_simp [hy.ne', hye]
  <;> ring

-- C1: algebra after the reciprocal diffusion has been bounded by a square root.
theorem inverse_variance_bound (ξ ε y K q : ℝ) (hξ : 0 < ξ)
    (hy : 0 < y) (he : 0 < ε) (hK : 0 < K) (hq : 0 < q)
    (h : ξ^2 ≤ q^2*(K*y+ε)) :
    1/q^2 ≤ (K*y+ε)/ξ^2 := by
  have hξ2 : 0 < ξ^2 := by positivity
  have hq2 : 0 < q^2 := by positivity
  apply (div_le_div_iff₀ hq2 hξ2).2
  simpa only [one_mul, mul_one, mul_comm] using h

-- B3: no change of variable or reconstruction of Gamma integral required.
theorem gamma_scaled (p y : ℝ) (hp : 0 < p) (hy : 0 < y) :
    (∫ s in Ioi (0 : ℝ), s^(p-1)*Real.exp (-(y*s))) =
      (1/y)^p * Real.Gamma p :=
  Real.integral_rpow_mul_exp_neg_mul_Ioi hp hy

-- B3: logarithmic inequality, avoiding calculus optimization.
theorem log_gamma_max (p u : ℝ) (hp : 0 < p) (hu : 0 < u) :
    p*Real.log u-u ≤ p*Real.log p-p := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hp)
  rw [Real.log_div hu.ne' hp.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  have he : p*(u/p-1)=u-p := by
    field_simp [hp.ne']
    <;> ring
  rw [he] at hh
  nlinarith only [hh]

-- Exponents: only the finite positive margin, not a second inverse moment.
theorem holder_budget (ν β : ℝ) (hβ : 0 < β) (h : β < ν) :
    1 < (1+ν/β)/2 ∧ β*((1+ν/β)/2) < ν := by
  have hdiv : 1 < ν/β := (lt_div_iff₀ hβ).2 (by simpa using h)
  have he : β*((1+ν/β)/2)=(β+ν)/2 := by
    field_simp [hβ.ne']
    <;> ring
  rw [he]
  constructor <;> linarith

example : (1:ℝ) < 3/2 ∧ (11:ℝ)/10 < 2*(3/2)/(1+3/2) ∧
    ((11:ℝ)/10)/(2-11/10) < 3/2 := by norm_num
end LSV.HestonPreparation
