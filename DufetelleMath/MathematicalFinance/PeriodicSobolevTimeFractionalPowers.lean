/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra
import Foundations.Analysis.BanachBinomial

/-! The two fractional power series used in the periodic recalibration map. -/

namespace DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

/-- The binomial square root of the unit plus the perturbation. -/
noncomputable def sqrtOneAdd (x : PeriodicSobolevTimeAlgebra hT s) : PeriodicSobolevTimeAlgebra hT s :=
  (Analysis.banachBinomialSeries ℝ (PeriodicSobolevTimeAlgebra hT s) ((1 : ℝ) / 2)).sum x

/-- The inverse square root of the unit plus the perturbation. -/
noncomputable def invSqrtOneAdd (x : PeriodicSobolevTimeAlgebra hT s) : PeriodicSobolevTimeAlgebra hT s :=
  (Analysis.banachBinomialSeries ℝ (PeriodicSobolevTimeAlgebra hT s) (-(1 : ℝ) / 2)).sum x

/-- Both normalized fractional powers admit their exact binomial
expansions throughout the open unit ball. -/
theorem fractionalPowers_hasFPowerSeriesOnBall :
    let A := PeriodicSobolevTimeAlgebra hT s
    HasFPowerSeriesOnBall (sqrtOneAdd : A → A) (Analysis.banachBinomialSeries ℝ A ((1 : ℝ) / 2)) 0 1 ∧
      HasFPowerSeriesOnBall (invSqrtOneAdd : A → A) (Analysis.banachBinomialSeries ℝ A (-(1 : ℝ) / 2)) 0 1 :=
  ⟨Analysis.binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one ℝ _ _ (by norm_num),
    Analysis.binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one ℝ _ _ (by norm_num)⟩

/-- On the open unit ball the two series are a square root and its
multiplicative inverse in the renormalized real time algebra. -/
theorem fractionalPowers_mul (x : PeriodicSobolevTimeAlgebra hT s) (hx : ‖x‖ < 1) :
    (sqrtOneAdd x)^2 = 1 + x ∧ invSqrtOneAdd x * sqrtOneAdd x = 1 :=
  ⟨Analysis.binomialSeries_half_sum_sq ℝ _ x hx, Analysis.binomialSeries_neg_half_mul_half ℝ _ x hx⟩

/-- On the half ball each fractional factor has the bound in Section 5. -/
theorem fractionalPowers_norm_le (x : PeriodicSobolevTimeAlgebra hT s) (hx : ‖x‖ ≤ 1 / 2) :
    ‖sqrtOneAdd x‖ ≤ ‖(1 : PeriodicSobolevTimeAlgebra hT s)‖ + 2 ∧
      ‖invSqrtOneAdd x‖ ≤ ‖(1 : PeriodicSobolevTimeAlgebra hT s)‖ + 2 :=
  ⟨Analysis.norm_binomialSeries_sum_le_of_norm_le_half ℝ _ _ (by norm_num) x hx,
    Analysis.norm_binomialSeries_sum_le_of_norm_le_half ℝ _ _ (by norm_num) x hx⟩

/-- The two fractional factors agree pointwise with the positive real
square root and its reciprocal. -/
theorem eval_fractionalPowers (tx : ↥(Set.Icc 0 T) × PeriodicUnitCell)
    (x : PeriodicSobolevTimeAlgebra hT s) (hx : ‖x‖ < 1) :
    let ev := evalAlgHom (hT := hT) (s := s) tx
    ev (sqrtOneAdd x) = Real.sqrt (1 + ev x) ∧
      ev (invSqrtOneAdd x) = (Real.sqrt (1 + ev x))⁻¹ := by
  intro ev
  have he : |ev x| < 1 := (Analysis.norm_algHom_apply_le ev x).trans_lt hx
  have hp : 0 ≤ 1 + ev x := by linarith only [(abs_lt.mp he).1]
  have hroot := Analysis.realAlgHom_banachBinomialSeries_sum ev ((1 : ℝ) / 2) (by norm_num) x hx
  have hinv := Analysis.realAlgHom_banachBinomialSeries_sum ev (-(1 : ℝ) / 2) (by norm_num) x hx
  refine ⟨hroot.trans (Real.sqrt_eq_rpow _).symm, hinv.trans ?_⟩
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hp, ← Real.sqrt_eq_rpow]

end DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra
