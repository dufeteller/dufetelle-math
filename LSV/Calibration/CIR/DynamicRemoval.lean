/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicDomination
import LSV.Calibration.CIR.DynamicAbsorb

/-!
# Removal of the logarithmic cutoff in the signed pairing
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
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

variable {δ : ℝ}


open Flux (radius radius_pos radius_le radius_limit)

theorem grad_integrable (hw : Integrable U.burden U.law) (hd : 0 ≤ δ) :
    Integrable (fun z => U.J z * U.grad δ z) U.law := by
  refine (integral_product_bound U.energy_budget.1.integrable hw
    (U.J_meas.mul (U.grad_meas δ)).aestronglyMeasurable ?_).1
  filter_upwards [U.burden_pos,U.grad_estimate hd] with z hz he
  exact ⟨U.energy.row_positive _ _,hz,he⟩

theorem grad_limit (hw : Integrable U.burden U.law) :
    Tendsto (fun n => ∫ z, U.J z * U.grad (radius n) z ∂U.law) atTop
      (𝓝 (∫ z, U.J z * U.grad 0 z ∂U.law)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (U.J_meas.mul (U.grad_meas _)).aestronglyMeasurable)
    (U.energy_budget.1.integrable.fun_add hw) (fun n => ?_) ?_
  · filter_upwards [U.burden_pos,U.grad_estimate (radius_pos n).le] with z hz he
    simpa only [Real.norm_eq_abs,inv_one,one_mul] using
      Dynamic.bilinear (U.energy.row_positive .price z) hz he one_pos
  filter_upwards [U.ae_fibres] with z hz
  have hp := (U.first_bounds hz).1
  exact tendsto_const_nhds.mul (tendsto_const_nhds.div (radius_limit.add tendsto_const_nhds)
    (by simpa using hp.ne'))

theorem test_limit (hw : Integrable U.burden U.law) :
    Tendsto (fun n => ∫ z, U.β z * U.test (radius n) z ∂U.law) atTop
      (𝓝 (∫ z, U.β z * U.test 0 z ∂U.law)) := by
  have hβ := U.F.paid_score U.score
  have hi := (memLp_two_iff_integrable_sq hβ.aestronglyMeasurable).mp hβ
  have hh : Integrable (fun _ => (2:ℝ)) U.law := by simpa using U.one_budget.integrable.const_mul 2
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (U.score.measurable.mul (U.test_meas _)).aestronglyMeasurable)
    (hi.fun_add ((hh.fun_add hw).const_mul 4)) (fun n => ?_) ?_
  · filter_upwards [U.ae_fibres] with z hz
    have hu := U.test_bound (δ := radius n) ⟨(radius_pos n).le,radius_le _⟩ hz
    rw [Real.norm_eq_abs,abs_mul]
    nlinarith only [hu,sq_abs (U.β z),sq_abs (U.test (radius n) z),
      sq_nonneg (|U.β z|-|U.test (radius n) z|),sq_nonneg (U.β z),sq_nonneg (U.test (radius n) z)]
  filter_upwards [U.ae_fibres] with z hz
  have hp := (U.first_bounds hz).1
  exact tendsto_const_nhds.mul ((radius_limit.add tendsto_const_nhds).log (by simpa using hp.ne'))

theorem log_parts (hw : Integrable U.burden U.law) :
    (∫ z, U.J z * U.grad 0 z ∂U.law) = -2*(∫ z, U.β z * U.test 0 z ∂U.law) := by
  refine tendsto_nhds_unique (U.grad_limit hw) (((U.test_limit hw).const_mul (-2)).congr ?_)
  intro n
  have hi := U.test_L2 hw (δ := radius n) ⟨(radius_pos _).le,radius_le _⟩
  exact (U.parts (U.test_derivative (radius_pos n)) ((U.flux_L2 hw).integrable_mul hi)
    ((U.F.paid_score U.score).integrable_mul hi) (U.grad_integrable hw (radius_pos _).le)).symm

end Quadratic.Construction
end
end LSV.Calibration.CIR
