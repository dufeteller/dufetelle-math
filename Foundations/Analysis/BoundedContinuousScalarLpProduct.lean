/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpBoundedMultiplier

/-! Multiplication by a bounded continuous scalar profile in the weighted price pivot. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

local notation "A" => BoundedContinuousFunction X ℝ
local notation "E" => (Lp ℝ 2 μ : Type _)

/-- The operator norm of multiplication is bounded by the supremum of the coefficient. -/
theorem norm_lpBoundedMultiplier_le (a : A) : ‖lpBoundedMultiplier (μ := μ) (p := 2) a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [lpBoundedMultiplier_coe a u] with x hx
  change ‖lpBoundedMultiplier a u x‖ ≤ ‖a‖*‖u x‖
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)

/-- The continuous bilinear realization of pointwise multiplication. -/
noncomputable def boundedContinuousScalarLpProduct : A →L[ℝ] E →L[ℝ] E := by
  let M : A →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := lpBoundedMultiplier
      map_add' a b := by
        apply ContinuousLinearMap.ext
        intro u
        apply Lp.ext
        filter_upwards [lpBoundedMultiplier_coe (a+b) u,lpBoundedMultiplier_coe a u,lpBoundedMultiplier_coe b u,
          Lp.coeFn_add (lpBoundedMultiplier a u) (lpBoundedMultiplier b u)] with x he ha hb hs
        change lpBoundedMultiplier (a+b) u x = (lpBoundedMultiplier a u+lpBoundedMultiplier b u) x
        rw [he,hs,Pi.add_apply,ha,hb]
        exact add_mul _ _ _
      map_smul' c a := by
        apply ContinuousLinearMap.ext
        intro u
        apply Lp.ext
        filter_upwards [lpBoundedMultiplier_coe (c • a) u,lpBoundedMultiplier_coe a u,
          Lp.coeFn_smul c (lpBoundedMultiplier a u)] with x he ha hs
        change lpBoundedMultiplier (c • a) u x = (c • lpBoundedMultiplier a u) x
        rw [he,hs,Pi.smul_apply,ha]
        exact mul_assoc _ _ _ }
  exact M.mkContinuous 1 fun a => (norm_lpBoundedMultiplier_le a).trans_eq (one_mul _).symm

/-- The bilinear map acts by the physical pointwise product. -/
theorem boundedContinuousScalarLpProduct_ae (a : A) (u : E) :
    boundedContinuousScalarLpProduct a u =ᵐ[μ] fun x => a x*u x := lpBoundedMultiplier_coe a u

/-- The mixed spatial product has constant one. -/
theorem norm_boundedContinuousScalarLpProduct_le (a : A) (u : E) :
    ‖boundedContinuousScalarLpProduct a u‖ ≤ ‖a‖*‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (norm_lpBoundedMultiplier_le a) (norm_nonneg _))

end DufetelleMath.Analysis
