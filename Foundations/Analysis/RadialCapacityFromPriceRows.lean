/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.RadialCalibrationCapacity
import Foundations.Analysis.PreconditionedDualModulus
import Mathlib.Analysis.Normed.Group.Constructions

/-! From the quoted Jacobian rows to the calibrated price enclosure of Proposition 40.2. -/

open Metric Set
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => (ι → ℝ)
private def priceCoordinateUnit (i : ι) : E := Pi.single i 1
local notation "e" => priceCoordinateUnit

/-- The factor `‖|B|L‖∞` uses the absolute matrix entries of the
preconditioner and the individual centered quote-derivative budgets. -/
noncomputable def preconditionedRowGrowth (B : E →L[ℝ] E) (L : ι → ℝ) : ℝ :=
  ‖fun i => ∑ j, |B (e j) i| * L j‖

private theorem apply_eq_sum_priceRows (B : E →L[ℝ] E) (x : E) (i : ι) :
    B x i = ∑ j, B (e j) i*x j := by
  have he : (∑ j, x j • e j) = x := by
    ext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp [priceCoordinateUnit,Pi.single_eq_same]
    · intro j _ hj
      simp [priceCoordinateUnit,Pi.single_eq_of_ne hj.symm]
    · simp
  have h := congrArg (fun y : E => B y i) he
  rw [map_sum,Finset.sum_apply] at h
  simp only [map_smul,Pi.smul_apply,smul_eq_mul] at h
  exact h.symm.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)

/-- Individual row moduli give the exact absolute-matrix budget needed
for the derivative of the preconditioned residual. -/
theorem norm_preconditioned_le_rowGrowth (B D : E →L[ℝ] E) (L : ι → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hRow : ∀ i, ‖(ContinuousLinearMap.proj i).comp D‖ ≤ L i*m) :
    ‖B.comp D‖ ≤ preconditionedRowGrowth B L*m := by
  have hH : 0 ≤ preconditionedRowGrowth B L := norm_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hH hm)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖B (D x) i‖ ≤ preconditionedRowGrowth B L*m*‖x‖
  calc
    _ = |∑ j, B (e j) i * D x j| := by rw [Real.norm_eq_abs,apply_eq_sum_priceRows]
    _ ≤ ∑ j, |B (e j) i| * |D x j| := by simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j : ι => B (e j) i * D x j) Finset.univ
    _ ≤ ∑ j, |B (e j) i| * (L j*m*‖x‖) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (((ContinuousLinearMap.proj j).comp D).le_of_opNorm_le (hRow j) x)
        (abs_nonneg _)
    _ = (∑ j, |B (e j) i| * L j)*m*‖x‖ := by
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ preconditionedRowGrowth B L*m*‖x‖ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hm) (norm_nonneg _)
      exact (le_abs_self _).trans (norm_le_pi_norm (fun i => ∑ j, |B (e j) i| * L j) i)

private noncomputable def priceRowRisk (weight : ι → ℝ) : E →L[ℝ] ℝ :=
  ∑ i, weight i • ContinuousLinearMap.proj i

/-- A rowwise uncertainty budget and dual cancellation yield the exact
radial calibration radius and the quadratic bound for the signed price. -/
theorem exists_radialCalibration_of_priceRows
    (Q : E → E) (DQ : E → E →L[ℝ] E) (B : E ≃L[ℝ] E)
    (P : E → ℝ) (DP : E → E →L[ℝ] ℝ) (risk L : ι → ℝ) (d : E)
    {e₀ Lp r : ℝ} (he : 0 ≤ e₀) (hr : 0 ≤ r)
    (hSmall : e₀+preconditionedRowGrowth B.toContinuousLinearMap L*r < 1)
    (hQ : ∀ x ∈ closedBall (0:E) r, HasFDerivAt Q (DQ x) x)
    (hP : ∀ x ∈ closedBall (0:E) r, HasFDerivAt P (DP x) x)
    (hQC : ContinuousOn DQ (closedBall (0:E) r)) (hPC : ContinuousOn DP (closedBall (0:E) r))
    (hZero : ‖ContinuousLinearMap.id ℝ E-B.toContinuousLinearMap.comp (DQ 0)‖ ≤ e₀)
    (hRow : ∀ x ∈ closedBall (0:E) r, ∀ i,
      ‖(ContinuousLinearMap.proj i).comp (DQ x-DQ 0)‖ ≤ L i*‖x‖)
    (hDual : DP 0 = ∑ i, risk i • (ContinuousLinearMap.proj i).comp (DQ 0))
    (hPrice : ∀ x ∈ closedBall (0:E) r, ‖DP x-DP 0‖ ≤ Lp*‖x‖)
    (hRes : ‖B d‖ ≤ (1-e₀)*r-preconditionedRowGrowth B.toContinuousLinearMap L*r^2/2) :
    let H := preconditionedRowGrowth B.toContinuousLinearMap L
    let v := 2*‖B d‖/(1-e₀+Real.sqrt ((1-e₀)^2-2*H*‖B d‖))
    ∃ x ∈ closedBall (0:E) v, Q x-Q 0 = d ∧
      (∀ y ∈ closedBall (0:E) r, Q y-Q 0 = d → y = x) ∧
      |P x-P 0-∑ i, risk i*d i| ≤ (Lp+∑ i, |risk i| * L i)/2*‖x‖^2 := by
  intro H v
  let l := priceRowRisk risk
  have hl (A : E →L[ℝ] E) : l.comp A = ∑ i, risk i • (ContinuousLinearMap.proj i).comp A := by
    ext x
    simp [l,priceRowRisk]
  have hd : l d = ∑ i, risk i*d i := by simp [l,priceRowRisk]
  have hM (x : E) (hx : x ∈ closedBall (0:E) r) : ‖DP x-l.comp (DQ x)‖ ≤ (Lp+∑ i, |risk i| * L i)*‖x‖ := by
    rw [hl]
    exact norm_dual_defect_le_of_row_moduli Finset.univ (DP 0) (DP x)
      (fun i => (ContinuousLinearMap.proj i).comp (DQ 0)) (fun i => (ContinuousLinearMap.proj i).comp (DQ x))
      risk L hDual (hPrice x hx) (fun i _ => by simpa only [← ContinuousLinearMap.comp_sub] using hRow x hx i)
  obtain ⟨x,hx,hQx,hUnique,_,hPx⟩ := exists_calibration_of_radial_quadratic_capacity Q DQ B P DP l d
    he (norm_nonneg _) hr hSmall hQ hP hQC hPC hZero
    (fun x hx => norm_preconditioned_le_rowGrowth B.toContinuousLinearMap _ _ (norm_nonneg x) (hRow x hx))
    (hDual.trans (hl (DQ 0)).symm) hM hRes
  exact ⟨x,hx,hQx,hUnique,by simpa only [hd] using hPx⟩

end DufetelleMath.Analysis
