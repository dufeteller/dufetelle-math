/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PointwiseBanachAlgebra
import Foundations.Analysis.BanachBinomial

/-! Local inversion and the positive square root in a represented real Banach algebra. -/

open scoped Ring

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : PointwiseBanachAlgebraData X Ω)

local notation "A" => PointwiseBanachAlgebra D
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)

/-- The unit expansions in the scaled norm with their actual pointwise values. -/
def HasPointwiseUnitSeries : Prop :=
  HasFPowerSeriesOnBall (fun x : A => (1+x)⁻¹ʳ) (alternatingGeometricSeries ℝ A) 0 1 ∧
  HasFPowerSeriesOnBall (banachBinomialSeries ℝ A ((1 : ℝ)/2)).sum
    (banachBinomialSeries ℝ A ((1 : ℝ)/2)) 0 1 ∧
  ∀ x : A, ‖x‖ < 1 → ∀ t : Ω, 0 < 1 + ev t x ∧
    ev t ((1+x)⁻¹ʳ) = (1 + ev t x)⁻¹ ∧
    ev t ((banachBinomialSeries ℝ A ((1 : ℝ)/2)).sum x) = Real.sqrt (1 + ev t x)

/-- Every real evaluation is contractive, so these two analytic series select
the physical reciprocal and the nonnegative square root on the same unit ball. -/
theorem hasPointwiseUnitSeries [CompleteSpace X] [Nonempty Ω] :
    HasPointwiseUnitSeries D := by
  refine ⟨_root_.hasFPowerSeriesOnBall_inverse_one_add ℝ A,
    binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one ℝ A _ (by norm_num),?_⟩
  intro x hx t
  let f := ev t
  have hh : |f x| < 1 := (norm_algHom_apply_le f x).trans_lt hx
  have hu : IsUnit (1+x) := by
    have h := (Units.oneSub (-x) ((norm_neg x).trans_lt hx)).isUnit
    simpa only [Units.val_oneSub, sub_neg_eq_add] using h
  refine ⟨by linarith [(abs_lt.mp hh).1],?_,?_⟩
  · have h := congrArg f (Ring.mul_inverse_cancel _ hu)
    rw [map_mul,map_one,map_add,map_one] at h
    exact (inv_eq_of_mul_eq_one_right h).symm
  · rw [realAlgHom_banachBinomialSeries_sum (ev t) _ (by norm_num) x hx,
        Real.sqrt_eq_rpow]

end DufetelleMath.Analysis
