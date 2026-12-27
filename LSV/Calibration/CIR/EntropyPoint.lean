/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DensityHeight

/-!
# Positive and negative logarithms near the degenerate boundary
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

def logCost (ν α δ : ℝ) := |ν/α * log (δ*α/ν)|

theorem slow_log {ν α δ y : ℝ} (hν : 0 < ν) (hα : 0 < α) (hd : 0 < δ) (hy : 0 < y) :
    -ν*log y ≤ δ*y^(-α) + logCost ν α δ := by
  let c := δ*α/ν
  have hc : 0 < c := by unfold c; positivity
  have he := log_le_sub_one_of_pos (mul_pos hc (rpow_pos_of_pos hy (-α)))
  rw [log_mul hc.ne' (rpow_pos_of_pos hy _).ne',log_rpow hy] at he
  have hh := mul_le_mul_of_nonneg_left he (div_pos hν hα).le
  have hl : ν/α*(c*y^(-α)) = δ*y^(-α) := by unfold c; field_simp
  have hr : ν/α*(-α*log y) = -ν*log y := by field_simp
  rw [mul_add,mul_sub,hr,hl] at hh
  change _ ≤ _ + |ν/α * log c|
  linarith only [hh,neg_le_abs (ν/α*log c),div_pos hν hα]

def tail (ν y : ℝ) := y^(ν-1)*exp (-(1*y))

theorem tail_integrable {ν : ℝ} (hν : 0 < ν) : Integrable (tail ν) ray :=
  HestonPreparation.gamma_scaled_integrable _ _ hν one_pos

def tailMass (ν : ℝ) := ∫ y, tail ν y ∂ray

theorem tail_nonneg (ν : ℝ) {y : ℝ} (hy : 0 < y) : 0 ≤ tail ν y := by unfold tail; positivity

theorem tailMass_nonneg (ν : ℝ) : 0 ≤ tailMass ν :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => tail_nonneg ν hy)

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (w : Inputs ι) (B : Barrier A.P A.U)

theorem log_upper (hp : B.Polynomial) {α δ y : ℝ} (hα : 0 < α) (hd : 0 < δ) (hy : 0 < y) :
    A.logRatio w y ≤ A.P.ν+A.dissipationScale w B+logCost A.P.ν α δ -
      log (A.slice w).L + δ*y^(-α) := by
  let S := A.slice w
  have hu := S.u_pos hy
  have hl := S.L_pos
  have he := log_le_sub_one_of_pos (mul_pos hy hu)
  rw [log_mul hy.ne' hu.ne'] at he
  change log (S.u y/(S.L*y^(A.P.ν-1))) ≤ _
  rw [log_div hu.ne' (by positivity),log_mul hl.ne' (by positivity),log_rpow hy]
  have hh : y*S.u y ≤ A.P.ν+A.dissipationScale w B := A.density_height w B hp hy
  change _ ≤ _ - log S.L + _
  linarith only [he,hh,slow_log A.P.positive hα hd hy]

theorem log_lower {y : ℝ} (hy : 0 < y) :
    (A.slice w).u y * (-A.logRatio w y) ≤ (A.slice w).u y*y + tail A.P.ν y := by
  let S := A.slice w
  have hu := S.u_pos hy
  have hl := S.L_pos
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-A.logRatio w y-y)) hu.le
  have hh : S.u y*exp (-A.logRatio w y-y) ≤ tail A.P.ν y := by
    rw [sub_eq_add_neg,exp_add,exp_neg]
    have ht : exp (A.logRatio w y) = S.u y/(S.L*y^(A.P.ν-1)) :=
      exp_log (by positivity)
    rw [ht,inv_div,← mul_assoc,mul_div_cancel₀ _ hu.ne',tail,one_mul,mul_assoc]
    exact mul_le_of_le_one_left (by positivity) S.L_le_one
  change S.u y * (-A.logRatio w y) ≤ S.u y*y + _
  linarith only [he,hh,hu]

end Stage

end
end LSV.Calibration.CIR
