/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicParts
import LSV.Calibration.CIR.DynamicDerivative

/-!
# Uniform domination for removal of the logarithmic cutoff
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


def test (δ : ℝ) (z : ℝ × ℝ) := log (δ+U.S first z)
def grad (δ : ℝ) (z : ℝ × ℝ) := U.dS first z/(δ+U.S first z)

theorem test_meas (δ : ℝ) : Measurable (U.test δ) :=
  (measurable_const.add (U.S_meas first)).log

theorem grad_meas (δ : ℝ) : Measurable (U.grad δ) :=
  (U.dS_meas first).div (measurable_const.add (U.S_meas first))

theorem test_derivative (hd : 0 < δ) :
    ∀ᵐ t ∂Fisher.times D.T, SectionDerivative univ
      (fun x => U.test δ (t,x)) (fun x => U.grad δ (t,x)) := by
  have hh := U.h.fibres
  rw [Sequence.base_plane] at hh
  filter_upwards [U.section_derivative first,Measure.ae_ae_of_ae_prod hh] with t ht he
  exact log_line ht (he.mono fun _ hz => Ioc_subset_Icc_self (U.first_bounds hz)) hd

theorem burden_eq (hz : U.h.Fibre z) : U.burden z = (1+U.J z^2) / U.S first z := by
  rw [U.first_eq hz,burden,div_div_eq_mul_div]

theorem burden_lower (hz : U.h.Fibre z) :
    (U.S first z)⁻¹ ≤ U.burden z ∧ U.J z ^ 2 ≤ U.burden z := by
  obtain ⟨hl,hu⟩ := U.first_bounds hz
  rw [U.burden_eq hz,← one_div]
  refine ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hl.le,?_⟩
  rw [le_div_iff₀ hl]
  exact (mul_le_of_le_one_right (sq_nonneg _) hu).trans (le_add_of_nonneg_left zero_le_one)

theorem test_bound (hd : δ ∈ Icc (0:ℝ) 1) (hz : U.h.Fibre z) :
    U.test δ z ^ 2 ≤ 4*(2+U.burden z) := by
  obtain ⟨hl,hu⟩ := U.first_bounds hz
  have h := le_add_of_nonneg_left (a := U.S first z) hd.1
  refine (log_square (hl.trans_le h)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (by linarith [hd.2] : δ+U.S first z ≤ 2) ?_) (by norm_num))
  exact (inv_anti₀ hl h).trans (U.burden_lower hz).1

theorem grad_estimate (hd : 0 ≤ δ) : ∀ᵐ z ∂U.law,
    (U.J z*U.grad δ z)^2 ≤ U.X z*U.burden z := by
  filter_upwards [U.slope_bound first,U.ae_fibres] with z h hz
  have hp := (U.first_bounds hz).1
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  change U.dS first z ^ 2 ≤ U.S first z * (1*U.X z) at h
  rw [one_mul] at h
  rw [U.burden_eq hz,grad,mul_pow,div_pow]
  calc
    _ ≤ (1+U.J z^2) * (U.S first z*U.X z / U.S first z^2) := by
      gcongr
      · simp
      · exact le_add_of_nonneg_left hd
    _ = _ := by field_simp

theorem test_L2 (hw : Integrable U.burden U.law) (hd : δ ∈ Icc (0:ℝ) 1) :
    MemLp (U.test δ) 2 U.law := by
  refine (memLp_two_iff_integrable_sq (U.test_meas δ).aestronglyMeasurable).mpr ?_
  have hi : Integrable (fun _ => (2:ℝ)) U.law := by simpa using U.one_budget.integrable.const_mul 2
  refine ((hi.fun_add hw).const_mul 4).mono' ((U.test_meas δ).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [U.ae_fibres] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact U.test_bound hd hz

theorem flux_L2 (hw : Integrable U.burden U.law) : MemLp U.J 2 U.law := by
  refine (memLp_two_iff_integrable_sq U.J_meas.aestronglyMeasurable).mpr
    (hw.mono' (U.J_meas.pow_const 2).aestronglyMeasurable ?_)
  filter_upwards [U.ae_fibres] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (U.burden_lower hz).2

end Quadratic.Construction
end
end LSV.Calibration.CIR
