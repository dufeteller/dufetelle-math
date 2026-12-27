/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicInterior

/-!
# Integrability of the actual mass, flux and source in (10.5) on positive time slabs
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


def densityMass (z : ℝ × ℝ) := U.F.q.q z * U.layer n z
def densityFlow (z : ℝ × ℝ) := U.F.q.q z * U.flow n z
def densitySource (z : ℝ × ℝ) := U.F.q.q z * U.reaction n z

theorem total_meas : Measurable U.total :=
  (((measurable_const.add (U.energy.row_meas _)).add (U.energy.row_meas _)).add U.burden_meas)

theorem total_int (hw : Integrable U.burden U.law) : Integrable U.total U.law :=
  ((U.one_budget.integrable.fun_add U.energy_budget.2.integrable).fun_add
    U.energy_budget.1.integrable).fun_add hw

theorem first_range (hz : U.Values z) : U.biased 0 z ∈ Ioc 0 1 := by
  rw [U.biased_first hz]
  exact U.first_bounds hz.fibre

theorem flow_int (hw : Integrable U.burden U.law) : Integrable (U.flow n) U.law := by
  have ha := fluxCost_pos P D.H.hi
  refine ((U.total_int hw).const_mul (fluxCost P D.H.hi*(3*C P.ν/radius n))).mono'
    (U.flow_meas n).aestronglyMeasurable ?_
  filter_upwards [U.paid_values,U.flow_total n] with z hz ht
  rw [Real.norm_eq_abs]
  have hu := (U.total_bounds hz).1
  refine ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left (U.ratio_bounds n hz).2 ha.le) ?_
    (sqrt_nonneg _) (mul_nonneg ha.le ((U.ratio_pos n hz).le.trans (U.ratio_bounds n hz).2)))
  exact (sqrt_le_iff).mpr ⟨by linarith,mul_le_mul_of_nonneg_right
    ((U.first_range hz).2.trans hu) (by linarith) |>.trans_eq (sq _).symm⟩

theorem reaction_int (hw : Integrable U.burden U.law) : Integrable (U.reaction n) U.law := by
  refine ((U.total_int hw).const_mul (2*sourceCost P * √(1/radius n))).mono'
    (U.reaction_meas n).aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs] using U.reaction_total n

theorem layer_paid : Integrable (U.layer n) U.law := by
  refine (U.one_budget.integrable.const_mul (3*C P.ν/radius n)).mono'
    (U.layer_meas n).aestronglyMeasurable ?_
  filter_upwards [U.paid_values] with z hz
  rw [Real.norm_eq_abs,U.layer_ratio n hz,abs_of_pos (mul_pos (U.ratio_pos n hz)
    (U.ℒ_bounds hz.fibre).1)]
  exact mul_le_mul (U.ratio_bounds n hz).2 (U.ℒ_bounds hz.fibre).2
    (U.ℒ_bounds hz.fibre).1.le ((U.ratio_pos n hz).le.trans (U.ratio_bounds n hz).2)

theorem terms (H : Interior D c d) (hw : Integrable U.burden U.law) :
    Chain.Terms c d (U.densityMass n) (U.densityFlow n) (U.densitySource n) :=
  ⟨U.F.q.measurable.mul (U.layer_meas n),U.F.q.measurable.mul (U.flow_meas n),
    U.F.q.measurable.mul (U.reaction_meas n),
    U.local_integral H (U.layer_meas n) (U.layer_paid n),
    U.local_integral H (U.flow_meas n) (U.flow_int n hw),
    U.local_integral H (U.reaction_meas n) (U.reaction_int n hw)⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
