/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.HomogeneousCost

/-!
# Exact reduction to the single integrability hypothesis of Lemma 4
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open scoped ContDiff
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ}

theorem control_paid : Integrable U.controlMean U.law := by
  have hi : Integrable (fun z => ∫ y, U.control z y ∂ray) (D.model P).base :=
    U.control_int.integral_prod_left
  rw [law,(U.F.paid_transfer _).1,Sequence.prices,
    (Fisher.density_transfer U.F.q U.F.equation.1 _).1,← Sequence.base_plane D P]
  refine (hi.bdd_mul (measurable_fst.pow_const U.F.m).aestronglyMeasurable
    (c := D.T^U.F.m) ?_).congr ?_
  · filter_upwards [Sequence.Limit.dates D P] with z hz
    rw [Real.norm_of_nonneg (pow_nonneg hz.1.le _)]
    exact pow_le_pow_left₀ hz.1.le hz.2 _
  filter_upwards [U.h.fibres] with z hz
  simp only [controlMean,mul_left_comm (U.F.q.q z),mul_div_cancel₀ _ hz.positive.ne']

theorem coarse_paid : Integrable (fun z => (U.S first z)⁻¹) U.law := by
  have hi := U.first_inverse.integrable
  simp only [rpow_neg_one] at hi
  refine (U.control_paid.fun_add hi).mono' (U.S_meas first).inv.aestronglyMeasurable ?_
  filter_upwards [U.ae_fibres,U.F.paid_ac.ae_le (U.F.prices_ac.ae_le
    U.control_int.prod_right_ae)] with z hz he
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (U.first_bounds hz).1.le),U.first_eq hz,inv_div]
  exact U.coarse_bound hz he

theorem burden_of_flux (hj : Integrable (fun z => U.J z^2 / U.S first z) U.law) :
    Integrable U.burden U.law := by
  refine (U.coarse_paid.fun_add hj).congr ?_
  filter_upwards [U.ae_fibres] with z hz
  rw [U.burden_eq hz,add_div,one_div]

end Quadratic.Construction
end
end LSV.Calibration.CIR
