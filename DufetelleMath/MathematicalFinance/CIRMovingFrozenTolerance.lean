/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingIncrementBudget

/-! One positive tolerance for both weights with no dependence on the center or time. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate a₀ a₁ r B ξ ε : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "C" => Real.sqrt (rate/ν)*cirHardyMultiplierBudget ν rate false
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ

def IsCIRMovingTolerance (a₀ a₁ r B ξ ε : ℝ) : Prop :=
  ∀ w : Bool, ε * cirMovingIncrementBudget hν hr w B a₁ ξ * (1+B*C) ≤
    cirMovingPrincipalCoercivity ν rate a₀ r ξ / 4

theorem exists_cirMovingTolerance (a₁ B : ℝ) (ha : 0 < a₀) (hg : r < 1) (hξ : 0 < ξ) :
    ∃ ε : ℝ, 0 < ε ∧ IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε := by
  let c (w : Bool) := cirMovingIncrementBudget hν hr w B a₁ ξ * (1+B*C)
  let D := max 1 (max (c false) (c true))
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hk : 0 < κ := cirMovingPrincipalCoercivity_pos ha hg hξ
  have he : 0 < κ/4/D := by positivity
  refine ⟨_,he,fun w => ?_⟩
  have h : c w ≤ D := by
    refine le_trans ?_ (le_max_right _ _)
    cases w
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h he.le).trans_eq (div_mul_cancel₀ _ hD.ne')

end DufetelleMath.MathematicalFinance
