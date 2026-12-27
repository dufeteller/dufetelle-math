/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicReaction

/-!
# A common integrable bound for the differentiated coefficients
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


def total (z : ℝ × ℝ) := 1+U.I z+U.X z+U.burden z

theorem total_budget (hp : 1 < p) (hk : 0 < K)
    (hw : Budget U.law U.burden (K*U.N^(1/p))) :
    Budget U.law U.total ((mass D.T m+2+K)*U.N) := by
  have h := ((U.one_budget.add U.energy_budget.2).add U.energy_budget.1).add hw
  have ht := D.pos
  have hm : 0 < mass D.T m := by unfold mass; positivity
  have hn : U.N^(1/p) ≤ U.N :=
    Real.rpow_le_self_of_one_le U.one_le ((div_le_one (by linarith)).mpr hp.le)
  exact ⟨h.integrable,h.upper.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hn hk.le,
      le_mul_of_one_le_right hm.le U.one_le])⟩

theorem total_bounds (hz : U.Values z) :
    1 ≤ U.total z ∧ U.I z ≤ U.total z ∧ U.X z ≤ U.total z ∧ U.burden z ≤ U.total z := by
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hi : 0 ≤ U.I z := U.energy.row_positive _ _
  have hw := (sq_nonneg _).trans (U.burden_lower hz.fibre).2
  unfold total
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem biased_first (hz : U.Values z) : U.biased 0 z = U.S first z := by
  rw [U.biased_eq 0 hz.fibre,U.layer_zero,U.first_eq hz.fibre]

theorem biased_ratio (hz : U.Values z) : U.biased n z = U.ratio n z * U.biased 0 z := by
  rw [U.ratio_eq n hz,div_mul_cancel₀ _ (U.biased_pos 0 hz).ne']

theorem layer_ratio (hz : U.Values z) : U.layer n z = U.ratio n z * U.ℒ z := by
  rw [ratio,div_mul_cancel₀ _ (U.ℒ_bounds hz.fibre).1.ne']

theorem ratio_pos (hz : U.Values z) : 0 < U.ratio n z :=
  lt_of_lt_of_le (by norm_num) (U.ratio_bounds n hz).1

theorem total_score (hz : U.Values z) : |U.J z| ≤ √(U.biased 0 z * U.total z) := by
  have ht := (U.total_bounds hz).2.2.2
  have hh := U.biased_pos 0 hz
  rw [U.burden_eq hz.fibre,← U.biased_first hz] at ht
  apply le_sqrt_of_sq_le
  rw [sq_abs,mul_comm]
  exact (le_add_of_nonneg_left zero_le_one).trans ((div_le_iff₀ hh).mp ht)

theorem total_mass (hz : U.Values z) :
    U.ℒ z/√(U.M z) ≤ √(U.biased 0 z * U.total z) := by
  have hm : 0 < U.M z := Physical.mean_pos _ _
  have hl := U.ℒ_bounds hz.fibre
  apply le_sqrt_of_sq_le
  rw [div_pow,sq_sqrt hm.le]
  refine le_trans ?_ (le_mul_of_one_le_right (U.biased_pos 0 hz).le (U.total_bounds hz).1)
  rw [U.biased_first hz,U.first_eq hz.fibre]
  exact div_le_div_of_nonneg_right (by nlinarith [hl.1,hl.2]) hm.le

theorem total_gradient (hz : U.Values z) :
    √(radius n*U.biased n z*U.X z) ≤ 2*U.ratio n z*√(U.biased 0 z * U.total z) := by
  have hb := U.ratio_pos n hz
  have hs := U.biased_pos 0 hz
  have ht := (U.total_bounds hz).1
  have hu := zero_lt_one.trans_le ht
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  apply (sqrt_le_iff).mpr
  rw [mul_pow,sq_sqrt (by positivity),U.biased_ratio n hz]
  refine ⟨by positivity,?_⟩
  have hh : radius n*U.ratio n z ≤ (2*U.ratio n z)^2 := by
    have hr := radius_le n
    nlinarith [mul_le_mul_of_nonneg_right hr hb.le,
      mul_le_mul_of_nonneg_right (U.ratio_bounds n hz).1 hb.le]
  rw [← mul_assoc, mul_assoc (radius n * U.ratio n z)]
  exact mul_le_mul hh (mul_le_mul_of_nonneg_left (U.total_bounds hz).2.2.1 hs.le)
    (mul_nonneg hs.le hx) (sq_nonneg _)

end Quadratic.Construction
end
end LSV.Calibration.CIR
