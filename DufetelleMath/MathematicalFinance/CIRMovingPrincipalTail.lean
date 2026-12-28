/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPrincipalForm

/-! Uniform cost of the conjugated vertical shifts, including the
correlated price current, on the full gamma strip. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

/-- Uniform bound for the quadratic vertical loss and the price of
absorbing the mixed loss with horizontal tolerance ε. -/
noncomputable def cirMovingShiftTailCost (rate a₁ ξ ε : ℝ) :=
  (rate/8 * (Real.sqrt a₁ * |ξ|))^2/(4*ε) + ξ^2/2*(rate/8)^2

private theorem shift_tail_algebra {α A B ξ ε m x t : ℝ}
    (hα : 0 ≤ α) (ha : α ≤ A) (hε : 0 < ε)
    (ht : |t| ≤ B*m*x) :
    α*t + ξ^2/2*α^2*m^2 ≤
      ε*x^2 + ((A*B)^2/(4*ε) + ξ^2/2*A^2)*m^2 := by
  have ht' : α*t ≤ A*B*m*x := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self t) hα).trans ?_
    exact (mul_le_mul ha ht (abs_nonneg _) (hα.trans ha)).trans_eq (by ring)
  have hy : A*B*m*x ≤ ε*x^2+(A*B)^2/(4*ε)*m^2 := by
    have hp : 0 < 4*ε := by positivity
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,←mul_assoc (4*ε) ((A*B)^2/(4*ε)),mul_div_cancel₀ _ hp.ne']
    nlinarith only [sq_nonneg (2*ε*x-A*B*m)]
  have hq := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα ha 2) (show 0 ≤ ξ^2/2 by positivity))
    (sq_nonneg m)
  exact (add_le_add (ht'.trans hy) hq).trans_eq (by ring)

variable {ν rate a₀ a₁ r : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j heavy false

/-- The diagonal of the actual shifted form dominates its zero-shift
comparison up to a horizontal fraction and a fixed tail budget. The
budget uses the strip endpoint, independently of the speed of the tilt. -/
theorem cirMovingPrincipalForm_tail (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ)
    (J : H →L[ℝ] H) {α ε : ℝ} (hα : 0 ≤ α) (hstrip : α ≤ rate/4)
    (hε : 0 < ε) (u : V) :
    let A := cirMovingPrincipalForm hν hr j heavy s ξ J
    A 0 u u ≤ A α u u + ε*‖X u‖^2 + cirMovingShiftTailCost rate a₁ ξ ε * ‖M u‖^2 := by
  intro A
  have hn := (s.crossMap μ ξ).le_of_opNorm_le (s.norm_crossMap_le μ ξ) (M u)
  have ht := (abs_real_inner_le_norm (s.crossMap μ ξ (M u)) (X u)).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have he := shift_tail_algebra (ξ := ξ) (show 0 ≤ α/2 by positivity)
    (show α/2 ≤ rate/8 by linarith) hε ht
  have hs := cirMovingPrincipalForm_shift hν hr j heavy s ξ J α u
  change A α u u = A 0 u u - _ - _ at hs
  rw [hs]
  unfold cirMovingShiftTailCost
  linarith only [he]

end DufetelleMath.MathematicalFinance
