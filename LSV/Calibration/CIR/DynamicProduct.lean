/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicWitness

/-!
# Integrability of each flux times a localized coefficient derivative
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}


theorem squared_slope : ∀ᵐ z ∂U.law,
    U.biased 0 z * U.dLog n z^2 ≤ 2*(cap P n+cap P 0)*U.X z := by
  filter_upwards [U.paid_values,U.response_weighted n,U.response_weighted 0] with z hz h h'
  have ha := mul_nonneg (U.biased_pos 0 hz).le (sq_nonneg (U.response n z + U.response 0 z))
  unfold dLog
  linarith

theorem product_integrable (j : ℕ) (hw : Integrable U.burden U.law) :
    Integrable (fun z => U.dLog n z*U.flow j z) U.law := by
  let A := 2*(cap P n+cap P 0)
  let B := (fluxCost P D.H.hi*cap P j)^2
  have ha : 0 < A := by dsimp [A]; linarith [cap_one P n,cap_one P 0]
  have hb : 0 ≤ B := sq_nonneg _
  refine (integral_product_bound (U.energy_budget.1.integrable.const_mul A)
    ((U.total_int hw).const_mul B)
    ((U.dLog_meas n).mul (U.flow_meas j)).aestronglyMeasurable ?_).1
  filter_upwards [U.paid_values,U.squared_slope n,U.flow_square j] with z hz hs hf
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have ht := zero_le_one.trans (U.total_bounds hz).1
  refine ⟨mul_nonneg ha.le hx,mul_nonneg hb ht,?_⟩
  rw [Pi.mul_apply,mul_pow]
  calc
    _ ≤ U.dLog n z^2 * (B*(U.biased 0 z*U.total z)) :=
      mul_le_mul_of_nonneg_left hf (sq_nonneg _)
    _ = U.biased 0 z*U.dLog n z^2*(B*U.total z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (mul_nonneg hb ht)

theorem coefficient_products (hw : Integrable U.burden U.law) :
    Integrable (fun z => U.dα n i z*U.flow n z) U.law ∧
    Integrable (fun z => U.dγ n i z*U.flow 0 z) U.law := by
  have h (j : ℕ) : Integrable (fun z => U.dα n i z*U.flow j z) U.law := by
    simpa only [dα,mul_assoc] using
      (U.coefficient_integrable n i (U.product_integrable n j hw)).2.2
  refine ⟨h n,?_⟩
  have hi := (h 0).bdd_mul (U.ratio_meas n).neg.aestronglyMeasurable
    (c := cap P n) (by
      filter_upwards [U.paid_values] with z hz
      rw [Real.norm_eq_abs,Pi.neg_apply,abs_neg,abs_of_pos (U.ratio_pos n hz)]
      exact (U.ratio_bounds n hz).2)
  simpa only [dγ,mul_assoc,Pi.neg_apply] using hi

theorem weighted_product {f g : Field} (H : Interior D c d) (hf : Measurable f)
    (hg : Measurable g) (hi : Integrable (fun z => f z*g z) U.law) :
    Integrable (fun z => f z*(U.F.q.q z*g z)) (area c d) := by
  refine (U.local_integral H (hf.mul hg) hi).congr (ae_of_all _ fun z => ?_)
  exact mul_left_comm _ _ _

end Quadratic.Construction
end
end LSV.Calibration.CIR
