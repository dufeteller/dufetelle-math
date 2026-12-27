/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicRepresentatives

/-!
# A common localized majorant for the ratio increments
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


def anchorCost (P : Parameters) (n : ℕ) :=
  2*cap P n^2*(3*C P.ν+2*cap P n)

theorem anchorCost_pos (P : Parameters) (n : ℕ) : 0 < anchorCost P n := by
  have ha := zero_lt_one.trans_le (cap_one P n)
  have hc := SmoothCut.pos P.ν
  unfold anchorCost
  positivity

theorem response_weighted : ∀ᵐ z ∂U.law,
    U.biased 0 z * U.response n z ^ 2 ≤ cap P n * U.X z := by
  filter_upwards [U.paid_values,U.response_bound n] with z hz ht
  have ha := (le_div_iff₀ (U.biased_pos n hz)).mp ht
  have hb := mul_le_mul_of_nonneg_right (U.ratio_bounds n hz).1 (U.biased_pos 0 hz).le
  rw [U.biased_ratio n hz] at ha
  have he := (mul_le_mul_of_nonneg_left hb (sq_nonneg (U.response n z))).trans ha
  unfold cap
  rw [mul_div_assoc]
  linarith

theorem anchor_bound : ∀ᵐ z ∂U.law,
    2*cap P n^2*(U.biased 0 z*(U.response 0 z^2+U.dLog n z^2)) ≤
      anchorCost P n*U.X z := by
  filter_upwards [U.paid_values,U.response_weighted n,U.response_bound 0] with z hz ht hu
  have he := (le_div_iff₀ (U.biased_pos 0 hz)).mp hu
  simp only [radius,pow_zero,div_one] at he
  rw [anchorCost,mul_assoc (2*cap P n^2) (3*C P.ν+2*cap P n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := mul_nonneg (U.biased_pos 0 hz).le (sq_nonneg (U.response n z + U.response 0 z))
  unfold dLog
  linarith

def anchor (K : ℝ) (z : ℝ × ℝ) :=
  (Chain.box (K+2)).indicator (fun x => anchorCost P n * U.X (z.1,x)) z.2

theorem anchor_nonneg (K : ℝ) (z : ℝ × ℝ) : 0 ≤ U.anchor n K z :=
  indicator_nonneg (fun _ _ => mul_nonneg (anchorCost_pos P n).le
    (U.energy.row_positive _ _)) _

theorem rectangle_int (H : Interior D c d) (hk : 0 < K) {f : Field}
    (hm : Measurable f) (hi : Integrable f U.law) :
    Integrable f ((spanTime c d).prod (line K)) := by
  obtain ⟨l,b,hl,_,h⟩ := Interior.prices U H hk
  have ht := (U.local_integral H hm hi).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := Chain.box K)))
  refine (ht.norm.const_mul l⁻¹).mono' hm.aestronglyMeasurable ?_
  filter_upwards [h] with z hz
  rw [norm_mul,Real.norm_of_nonneg (hl.le.trans hz.1),← mul_assoc,inv_mul_eq_div]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hl).mpr hz.1)

theorem anchor_int (H : Interior D c d) (hk : 0 < K) :
    Integrable (U.anchor n K) (area c d) := by
  let J := Chain.box (K+2)
  have he : U.anchor n K = (univ ×ˢ J).indicator (fun z => anchorCost P n * U.X z) := by
    funext z
    by_cases hz : z.2 ∈ J <;> simp [anchor,indicator,mem_prod,J] at hz ⊢ <;> simp [hz]
  rw [he,integrable_indicator_iff (MeasurableSet.univ.prod (show MeasurableSet J from measurableSet_Icc)),IntegrableOn,
    area,← Measure.prod_restrict,Measure.restrict_univ]
  exact (U.rectangle_int H (by linarith : 0 < K+2) (U.energy.row_meas _)
    U.energy_budget.1.integrable).const_mul _

end Quadratic.Construction
end
end LSV.Calibration.CIR
