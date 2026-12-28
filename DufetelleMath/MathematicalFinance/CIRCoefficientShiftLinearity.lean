/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceAdjointCoordinates

/-! Operator continuity of the stationary CIR coefficient translation. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μ : Type)

/-- Translation is a contraction on the bounded coefficient classes. -/
noncomputable def cirPriceShiftCoefficientMap : B →L[ℝ] B := by
  let P := cirPriceShiftCoefficient hν hr j h heavy
  let q := quasiMeasurePreserving_cirPriceShift hν hr j h heavy
  have hP := cirPriceShiftCoefficient_ae hν hr j h heavy
  let L : B →ₗ[ℝ] B :=
    { toFun := P
      map_add' := by
        intro a b
        apply Lp.ext
        filter_upwards [hP (a+b),hP a,hP b,q.ae_eq_comp (Lp.coeFn_add a b),Lp.coeFn_add (P a) (P b)]
          with z h0 ha hb hz hh
        change (a+b) (z.1+h,z.2) = a (z.1+h,z.2)+b (z.1+h,z.2) at hz
        rw [h0,hz,hh,Pi.add_apply,ha,hb]
      map_smul' := by
        intro c a
        apply Lp.ext
        filter_upwards [hP (c • a),hP a,q.ae_eq_comp (Lp.coeFn_smul c a),
          Lp.coeFn_smul c (P a)] with z h0 ha hz hh
        change (c • a) (z.1+h,z.2) = c • a (z.1+h,z.2) at hz
        change P (c • a) z = (c • P a) z
        rw [h0,hz,hh,Pi.smul_apply,ha] }
  refine L.mkContinuous 1 fun b => ?_
  change ‖P b‖ ≤ 1*‖b‖
  rw [one_mul]
  exact norm_cirPriceShiftCoefficient_le hν hr j h heavy b

theorem cirPriceShiftCoefficientMap_apply (b : B) :
    cirPriceShiftCoefficientMap hν hr j h heavy b = cirPriceShiftCoefficient hν hr j h heavy b := rfl

/-- The transformed score is an affine continuous function of the original
normalization score as an essential supremum class. -/
theorem continuous_cirPriceShiftTestScore {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j h : ℝ) (heavy vertical : Bool) :
    Continuous (cirPriceShiftTestScore hν hr j h heavy vertical) := by
  change Continuous (fun b => (cirPriceShiftCoefficientMap (lt_trans zero_lt_one hν) hr j h heavy) b+
    (if vertical then 0 else cirPriceShiftScoreCorrection ν rate j h heavy))
  exact (cirPriceShiftCoefficientMap (lt_trans zero_lt_one hν) hr j h heavy).continuous.add continuous_const

end DufetelleMath.MathematicalFinance
