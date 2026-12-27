/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicRemoval
import LSV.Calibration.CIR.DynamicReduction

/-!
# Separation and absorption of the regular signed term in (10.1)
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


def regular := ∫ z, U.β z*log (U.M z/U.ℒ z) ∂U.law
def singular := ∫ z, U.β z*log (1/U.ℒ z) ∂U.law

theorem singular_integrable (hp : 1 ≤ p) (h : U.InverseMoment p K) :
    Integrable (fun z => U.β z*log (1/U.ℒ z)) U.law := by
  simp only [one_div,log_inv,mul_neg]
  exact ((U.F.paid_score U.score).integrable_mul (U.log_inverse hp h)).neg

theorem separate (hp : 1 ≤ p) (h : U.InverseMoment p K) :
    U.signed = U.regular - U.singular := by
  rw [eq_sub_iff_add_eq,signed,singular,regular,← integral_add U.integrable (U.singular_integrable hp h)]
  apply integral_congr_ae
  filter_upwards [U.ae_fibres] with z hz
  rw [log_div (Physical.mean_pos _ _).ne' (U.ℒ_bounds hz).1.ne',one_div,log_inv,← mul_add,sub_eq_add_neg]

theorem regular_eq (hw : Integrable U.burden U.law) :
    U.regular = ∫ z, U.J z * U.grad 0 z / 2 ∂U.law := by
  have he : U.regular = -(∫ z, U.β z * U.test 0 z ∂U.law) := by
    rw [regular,← integral_neg]
    apply integral_congr_ae
    filter_upwards [U.ae_fibres] with z hz
    rw [test,zero_add,U.first_eq hz,← inv_div,log_inv,mul_neg]
  rw [he,integral_div,U.log_parts hw]
  ring

theorem is_regular (hw : Budget U.law U.burden (K*U.N^(1/p))) :
    Dynamic.Tuning.Regular p U.law K U.N U.regular := by
  refine ⟨U.X,U.burden,fun z => U.J z * U.grad 0 z / 2,
    U.energy_budget.1,hw,((U.J_meas.mul (U.grad_meas _)).div_const 2).aestronglyMeasurable,
    ?_,(U.regular_eq hw.integrable).le⟩
  filter_upwards [U.burden_pos,U.grad_estimate le_rfl] with z hz he
  refine ⟨U.energy.row_positive _ _,hz,?_⟩
  nlinarith only [he,sq_nonneg (U.J z * U.grad 0 z)]

variable {ξ : ℝ} (s : Dynamic.Tuning p 1 ξ)

theorem uniform_regular (D : Market) (P : Parameters) (K : ℝ) (hm : s.P ≤ m)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ U : Construction (D.withTarget A) P μ m, U.InverseMoment p K →
        |U.regular| ≤ ε*U.N+C := by
  obtain ⟨B,hB,h⟩ := uniform_burden s D P K hm hi
  obtain ⟨C,hC⟩ := Dynamic.regular_small (Ω := ℝ × ℝ) (s.index rfl) hB he
  refine ⟨C,?_⟩
  intro a A ha V hl
  have hb := h A ha V hl
  have hq := hC V.one_le V.energy_budget.1 hb
    (V.J_meas.mul (V.grad_meas 0)).aestronglyMeasurable
    (show ∀ᵐ z ∂V.law, 0 ≤ V.X z ∧ 0 ≤ V.burden z ∧
        (V.J z * V.grad 0 z)^2 ≤ V.X z*V.burden z from by
      filter_upwards [V.burden_pos,V.grad_estimate le_rfl] with z hz hg
      exact ⟨V.energy.row_positive _ _,hz,hg⟩)
  rw [V.regular_eq hb.integrable,integral_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans hq.2

end Quadratic.Construction
end
end LSV.Calibration.CIR
