/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorMultiplier

/-! Smooth bounded approximation for the reference state in the conjugated graph. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open scoped Topology

/-- Smooth bounded cutoffs of the positive exponential in the factor variable.
The rational cutoff also controls its first derivative at both ends. -/
noncomputable def cirClippedTilt (a δ y : ℝ) : ℝ :=
  Real.exp (a*y/2) / (1 + δ * Real.exp (a*y/2))

variable {a δ : ℝ}

theorem cirClippedTilt_smooth (a : ℝ) (hd : 0 < δ) :
    ContDiff ℝ ∞ (cirClippedTilt a δ) := by
  unfold cirClippedTilt
  exact ContDiff.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

theorem cirClippedTilt_deriv (a : ℝ) (hd : 0 < δ) (y : ℝ) :
    deriv (cirClippedTilt a δ) y =
      a/2 * Real.exp (a*y/2) / (1 + δ * Real.exp (a*y/2))^2 := by
  have he : HasDerivAt (fun x => Real.exp (a*x/2)) (Real.exp (a*y/2) * (a/2)) y := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id y).const_mul a).div_const 2).exp
  refine Eq.trans ((he.div ((he.const_mul δ).const_add 1) (by dsimp; positivity))).deriv ?_
  ring

theorem cirClippedTilt_bounds (a : ℝ) (hd : 0 < δ) (y : ℝ) :
    ‖cirClippedTilt a δ y‖ ≤ 1/δ ∧ ‖deriv (cirClippedTilt a δ) y‖ ≤ |a/2| / δ ∧
    ‖cirClippedTilt a δ y‖ ≤ Real.exp (a*y/2) ∧
    ‖deriv (cirClippedTilt a δ) y‖ ≤ |a/2| * Real.exp (a*y/2) := by
  rw [cirClippedTilt_deriv a hd]
  unfold cirClippedTilt
  let z := Real.exp (a*y/2)
  have hz : 0 < z := Real.exp_pos _
  have h : 1 ≤ 1+δ*z := le_add_of_nonneg_right (by positivity)
  have hh : 1+δ*z ≤ (1+δ*z)^2 := le_self_pow₀ h (by decide)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_div, abs_mul,
    abs_of_pos hz, abs_of_nonneg (sq_nonneg (1+δ*z))]
  refine ⟨?_,?_,div_le_self hz.le h,div_le_self (by positivity) (h.trans hh)⟩
  · rw [div_le_div_iff₀ (by positivity) hd,one_mul,mul_comm]
    exact le_add_of_nonneg_left zero_le_one
  · rw [div_le_div_iff₀ (by positivity) hd,mul_assoc,mul_comm z]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans hh) (abs_nonneg _)

theorem cirClippedTilt_limit (a y : ℝ) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => cirClippedTilt a (δ n) y) atTop (𝓝 (Real.exp (a*y/2))) ∧
    Tendsto (fun n => deriv (cirClippedTilt a (δ n)) y) atTop (𝓝 (a/2 * Real.exp (a*y/2))) := by
  have h : Tendsto (fun n => 1 + δ n * Real.exp (a*y/2)) atTop (𝓝 1) := by
    simpa only [zero_mul,add_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).add (ht.mul_const (Real.exp (a*y/2)))
  constructor
  · simpa only [cirClippedTilt,div_one] using!
      (tendsto_const_nhds (x:=Real.exp (a*y/2))).div h one_ne_zero
  · simp only [cirClippedTilt_deriv _ (hd _)]
    simpa only [one_pow,div_one] using!
      (tendsto_const_nhds (x:=a/2*Real.exp (a*y/2))).div (h.pow 2) (by simp)

end DufetelleMath.MathematicalFinance
