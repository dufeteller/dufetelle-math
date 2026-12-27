/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReciprocalCost

/-!
# Pass to the limit in the signed pairing with the time score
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


open Flux (radius radius_pos radius_le radius_limit)
variable (n : ℕ)

variable (hr : ∀ᵐ z ∂U.law, U.Reverse z) (hc : Budget U.law U.premium K)


include hr hc

theorem reciprocal_derivative :
    ∀ᵐ t ∂Fisher.times D.T, SectionDerivative univ
      (fun x => log (U.R n (t,x))) (fun x => U.logSlope n (t,x)) := by
  have hh := U.h.fibres
  rw [Sequence.base_plane] at hh
  have hi := (integral_product_bound hc.integrable U.energy_budget.1.integrable
    (U.logSlope_meas n).aestronglyMeasurable (by
      filter_upwards [U.logSlope_cost n hr] with z hz
      exact ⟨hz.1,U.energy.row_positive _ _,hz.2.1⟩)).1
  filter_upwards [U.section_derivative (invWeight n),U.local_paid hi,
    Measure.ae_ae_of_ae_prod hh] with t ht hu he
  exact Projection.log_derivative ht (he.mono fun _ hx => (U.invWeight_range n hx).1) hu

theorem reciprocal_pairing :
    (2*(∫ z, U.β z*log (U.R n z) ∂U.law))^2 ≤ K*U.N := by
  have hj : MemLp U.J 2 U.law := by
    refine (memLp_two_iff_integrable_sq U.J_meas.aestronglyMeasurable).mpr
      (hc.integrable.mono' (U.J_meas.pow_const 2).aestronglyMeasurable ?_)
    filter_upwards [U.ae_fibres] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (U.premium_low hz).2.1
  have hl : MemLp (fun z => log (U.R n z)) 2 U.law := by
    have hm := (U.S_meas (invWeight n)).log
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      ((hc.integrable.const_mul 4).mono' (hm.pow_const 2).aestronglyMeasurable ?_)
    filter_upwards [U.ae_fibres,hr] with z hz hi
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact U.log_cost n hz hi
  obtain ⟨hi,hb⟩ := integral_product_bound hc.integrable U.energy_budget.1.integrable
    (U.J_meas.mul (U.logSlope_meas n)).aestronglyMeasurable (by
      filter_upwards [U.logSlope_cost n hr] with z hz
      exact ⟨hz.1,U.energy.row_positive _ _,hz.2.2⟩)
  have he := U.parts (U.reciprocal_derivative n hr hc)
    (hj.integrable_mul hl) ((U.F.paid_score U.score).integrable_mul hl) hi
  simp only [Pi.mul_apply] at hb
  rw [he,neg_mul,neg_sq] at hb
  exact hb.trans (mul_le_mul hc.upper U.energy_budget.1.upper
    (integral_nonneg (U.energy.row_positive _))
    ((integral_nonneg_of_ae ((U.logSlope_cost n hr).mono fun _ hz => hz.1)).trans hc.upper))

theorem reciprocal_score_limit :
    Tendsto (fun n => ∫ z, U.β z*log (U.R n z) ∂U.law) atTop (𝓝 (-U.signed)) := by
  have hβ := U.F.paid_score U.score
  have hi := (memLp_two_iff_integrable_sq hβ.aestronglyMeasurable).mp hβ
  rw [signed,← integral_neg]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (U.score.measurable.mul (U.S_meas (invWeight n)).log).aestronglyMeasurable)
    (hi.fun_add (hc.integrable.const_mul 4)) (fun n => ?_) ?_
  · filter_upwards [U.ae_fibres,hr] with z hz h
    have hu := U.log_cost n hz h
    rw [Real.norm_eq_abs,abs_mul]
    nlinarith only [hu,sq_abs (U.β z),sq_abs (log (U.R n z)),
      sq_nonneg (|U.β z|-|log (U.R n z)|),sq_nonneg (U.β z),sq_nonneg (log (U.R n z))]
  filter_upwards [U.ae_fibres] with z hz
  have hp : 0 < U.M z := Physical.mean_pos _ _
  have ht := ((U.reciprocal_limit hz).log (inv_ne_zero hp.ne')).const_mul (U.β z)
  rwa [log_inv,mul_neg] at ht

theorem signed_square : (2*U.signed)^2 ≤ K*U.N := by
  have ht := ((U.reciprocal_score_limit hr hc).const_mul 2).pow 2
  rw [mul_neg,neg_sq] at ht
  exact le_of_tendsto ht (Eventually.of_forall fun n => U.reciprocal_pairing n hr hc)
end Quadratic.Construction
end
end LSV.Calibration.CIR
