/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicNonlinearSourceDerivative

/-! The two ratios in the differential combine into the fibre average of
the original moment kernel. -/

open MeasureTheory Set
open scoped Ring

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s
private abbrev FibrePoint (T : ℝ) := ↥(Icc 0 T) × PeriodicUnitCell

/-- At each evaluation point, the inverse of an algebra unit is
the inverse of its scalar value. -/
theorem PeriodicSobolevTimeAlgebra.eval_inverse_of_isUnit (tx : FibrePoint T) (g : Z (hT := hT) (s := s)) (hg : IsUnit g) :
    PeriodicSobolevTimeAlgebra.evalAlgHom tx g⁻¹ʳ =
      (PeriodicSobolevTimeAlgebra.evalAlgHom tx g)⁻¹ := by
  let ev := PeriodicSobolevTimeAlgebra.evalAlgHom (hT := hT) (s := s) tx
  have hn : ev g ≠ 0 := (hg.map ev.toMonoidHom).ne_zero
  have h := congrArg ev (Ring.mul_inverse_cancel g hg)
  rw [map_mul, map_one] at h
  exact mul_left_cancel₀ hn (h.trans (mul_inv_cancel₀ hn).symm)

private theorem eval_periodicPriceFibreAverage_slice (g : Z (hT := hT) (s := s))
    (tx : FibrePoint T) (y : ℝ) :
    PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y)
        (periodicPriceFibreAverage g) =
      PeriodicSobolevTimeAlgebra.evalAlgHom tx (periodicPriceFibreAverage g) := by
  rw [eval_periodicPriceFibreAverage, eval_periodicPriceFibreAverage]
  rfl

set_option maxHeartbeats 1500000 in
/-- A fibre-constant coefficient pulls out of the average of a product. -/
theorem periodicPriceFibreAverage_mul_of_constant_on_fibres (g u : Z (hT := hT) (s := s))
    (hg : ∀ (tx : FibrePoint T) (y : ℝ),
      PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y) g =
        PeriodicSobolevTimeAlgebra.evalAlgHom tx g) :
    periodicPriceFibreAverage (g * u) = g * periodicPriceFibreAverage u := by
  apply PeriodicSobolevTimeAlgebra.ext_eval
  intro tx
  rw [map_mul, eval_periodicPriceFibreAverage (g*u), eval_periodicPriceFibreAverage u,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  simp only [map_mul, hg tx y]

private theorem periodicPriceFibreAverage_inv_average_mul (g u : Z (hT := hT) (s := s))
    (hg : IsUnit (periodicPriceFibreAverage g)) :
    periodicPriceFibreAverage ((periodicPriceFibreAverage g)⁻¹ʳ * u) =
      (periodicPriceFibreAverage g)⁻¹ʳ * periodicPriceFibreAverage u := by
  apply periodicPriceFibreAverage_mul_of_constant_on_fibres
  intro tx y
  rw [PeriodicSobolevTimeAlgebra.eval_inverse_of_isUnit _ _ hg,
    PeriodicSobolevTimeAlgebra.eval_inverse_of_isUnit _ _ hg, eval_periodicPriceFibreAverage_slice]

set_option maxHeartbeats 1900000 in
/-- The factor variation is the projection of multiplication by
the moment kernel `v/A - 1/q` in the periodic algebra. -/
theorem periodicRelativeFactorMomentDerivative_eq_projection (v p u : Z (hT := hT) (s := s))
    (hq : IsUnit (periodicPriceFibreAverage p)) (hA : IsUnit (periodicPriceFibreAverage (v*p))) :
    periodicRelativeFactorMomentDerivative v p u =
      periodicPriceFibreAverage
        ((v * (periodicPriceFibreAverage (v*p))⁻¹ʳ - (periodicPriceFibreAverage p)⁻¹ʳ) * u) := by
  unfold periodicRelativeFactorMomentDerivative
  have h : (v * (periodicPriceFibreAverage (v*p))⁻¹ʳ) * u =
      (periodicPriceFibreAverage (v*p))⁻¹ʳ * (v*u) := by
    rw [mul_comm v, mul_assoc]
  rw [sub_mul, h, show ∀ a b : Z (hT := hT) (s := s),
    periodicPriceFibreAverage (a-b) = periodicPriceFibreAverage a - periodicPriceFibreAverage b from
      (periodicTimeAlgebraFibreProjection (hT := hT) (s := s)).map_sub]
  rw [periodicPriceFibreAverage_inv_average_mul _ _ hA,
    periodicPriceFibreAverage_inv_average_mul _ _ hq, mul_comm (periodicPriceFibreAverage (v*u)),
    mul_comm (periodicPriceFibreAverage u)]

end DufetelleMath.MathematicalFinance
