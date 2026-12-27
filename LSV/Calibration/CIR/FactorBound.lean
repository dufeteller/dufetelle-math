/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.EntropyAbsorption
import LSV.Calibration.CIR.FactorCorrection
import LSV.Calibration.CIR.MixedWork

/-!
# Controlling the factor remainder by the absolute entropy
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (w : Inputs ι) (B : Barrier A.P A.U)

open Mode.Growth (const)
variable (hp : B.Polynomial)

include hp in
theorem correction_bound :
    A.avg w (A.correction w) ≤ (A.P.ν+2)*(A.absoluteEntropy w+1) := by
  have hh := (A.logRatio_growth w B hp).abs
  have hd := (const (A.P.ν+2)).mul (hh.add (const 1))
  have hl := A.avg_mono w (A.correction_growth w B hp) hd
  rw [avg_const_mul,avg_add _ _ hh (const _),avg_const] at hl
  apply hl
  intro y hy
  obtain ⟨h₁,h₂,_⟩ := A.U.mode.first_bounds hy
  have hn := A.P.positive
  unfold correction
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul ?_ ((abs_sub _ _).trans (by rw [abs_one])) (abs_nonneg _) (by positivity)
  refine (abs_add_le ..).trans (add_le_add ?_ (A.U.mode.second_bounds hy).2)
  rw [abs_of_nonneg (mul_nonneg hn.le h₁)]
  exact mul_le_of_le_one_right hn.le h₂

include hp in
theorem first_bound :
    -A.absoluteEntropy w ≤ A.avg w (fun y => y*A.U.mode.first y*A.logRatio w y) := by
  have hh := A.logRatio_growth w B hp
  have hl := A.avg_mono w ((const (-1)).mul hh.abs)
    ((Mode.Growth.id.mul A.U.mode.first_growth).mul hh)
  rw [avg_const_mul,neg_one_mul] at hl
  apply hl
  intro y hy
  have h := A.U.mode.first_bounds hy
  rw [neg_one_mul,neg_le]
  refine (neg_le_abs _).trans ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg hy.le h.1)]
  exact mul_le_of_le_one_left (abs_nonneg _) (h.2.2.trans (A.U.mode.bounds hy).2)

def _root_.LSV.Calibration.CIR.Parameters.factorConstant (P : Parameters) :=
  P.σ^2/2*(P.ν+2) + P.κ*(P.ν+1)

include hp in
theorem factor_bound :
    A.factorWork w B ≤ -(A.P.σ^2/2)*A.I w B + A.P.factorConstant*(A.absoluteEntropy w+1) := by
  have hn := A.P.positive
  have hk := A.P.hk
  have he : A.edgeMass w ≤ A.P.ν+1 :=
    (A.edgeMass_bound w).2.trans (mul_le_of_le_one_right (by positivity) (A.slice w).L_le_one)
  change A.P.ν*(A.slice w).L + _ ≤ _ at he
  rw [A.factor_formula w B hp,Parameters.factorConstant]
  linarith only [mul_le_mul_of_nonneg_left (A.correction_bound w B hp)
    (sq_nonneg A.P.σ),mul_le_mul_of_nonneg_left he hk.le,
    mul_le_mul_of_nonneg_left (A.first_bound w B hp) hk.le,
    mul_nonneg (mul_pos hk hn).le (A.absoluteEntropy_nonneg w)]

end Stage

end
end LSV.Calibration.CIR
