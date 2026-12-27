/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainPoint
import LSV.Calibration.CIR.GainBudget
import LSV.Calibration.CIR.UniformCost

/-!
# Spatial derivative and square integrability of the logarithmic tests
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
open Gain (order dual eta beta)
variable (n : ℕ) {j : ℕ}


theorem floor_cap (hz : U.Values z) :
    (U.base n z)⁻¹ ≤ (radius n^order P.ν)⁻¹ :=
  inv_anti₀ (rpow_pos_of_pos (radius_pos n) _) (le_add_of_nonneg_right (U.biased_pos n hz).le)

theorem gradBase_L2 : MemLp (U.gradBase n) 2 U.law := by
  refine (memLp_two_iff_integrable_sq (U.gradBase_meas n).aestronglyMeasurable).mpr ?_
  refine (((U.energy_budget.1.integrable.mul_const (radius n^order P.ν)⁻¹).div_const
    (radius n)).const_mul (SmoothCut.C P.ν)).mono'
      ((U.gradBase_meas n).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [U.paid_values,U.gradBase_square n] with z hz h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (U.floor_cap n hz) (U.energy.row_positive _ _))
    (radius_pos n).le) (SmoothCut.pos _).le)

theorem logBase_L2 : MemLp (U.logBase n) 2 U.law := by
  refine (memLp_two_iff_integrable_sq (U.logBase_meas n).aestronglyMeasurable).mpr ?_
  let K := radius n^order P.ν+(multiplier P n).B+(radius n^order P.ν)⁻¹
  refine (U.one_budget.integrable.const_mul (4*K)).mono'
    ((U.logBase_meas n).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [U.paid_values] with z hz
  have hh : U.biased n z ≤ (multiplier P n).B :=
    (le_abs_self _).trans ((abs_integral_le_integral_abs).trans
      (U.density_row (multiplier P n) hz.fibre).2)
  rw [Real.norm_of_nonneg (sq_nonneg _),mul_one]
  exact (log_square (U.base_pos n hz)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_right hh _) (U.floor_cap n hz)) (by norm_num))

theorem logBase_derivative : ∀ᵐ t ∂Fisher.times D.T, SectionDerivative univ
    (fun x => U.logBase n (t,x)) (fun x => U.gradBase n (t,x)) := by
  have hv := U.values
  rw [Sequence.base_plane] at hv
  have hg := U.gradBase_L2 n
  have hh : MemLp (fun _ => (1:ℝ)) 2 U.law := by
    refine (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr ?_
    simpa using U.one_budget.integrable
  have hi : Integrable (U.gradBase n) U.law := by
    simpa only [Pi.mul_def,mul_one] using hg.integrable_mul hh
  filter_upwards [U.section_derivative (multiplier P n),U.local_paid hi,
    Measure.ae_ae_of_ae_prod hv] with t ht hu he
  refine Projection.log_derivative (u := fun x => U.base n (t,x)) ?_
    (he.mono fun _ hx => U.base_pos n hx) hu
  have hc : SectionDerivative univ (fun _ => -(radius n^order P.ν)) (fun _ => 0) :=
    .smooth_line contDiff_const fun _ => hasDerivAt_const _ _
  refine (ht.sub hc).replace (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · simp only [base,biased,sub_neg_eq_add,add_comm]
  simp [dBiased]
end Quadratic.Construction
end
end LSV.Calibration.CIR
