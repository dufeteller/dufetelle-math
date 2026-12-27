/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainTests

/-!
# Weighted pairings and square integrability for the scaled flux fields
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

variable {B d H : ℝ} {f g : Field}


def pairCost (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (T : ℝ) (m : ℕ) (B : ℝ) :=
  |commonCost P μ T m| + |B| + 1

theorem pairCost_pos (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) (T : ℝ) (m : ℕ) (B : ℝ) :
    0 < pairCost P μ T m B := by unfold pairCost; positivity

theorem pair_bound (hn : P.ν ≤ m) (hm : 2 < (m:ℝ))
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (hd : 0 < d) (hH : 0 ≤ H)
    (hf : Budget U.law (fun z => |f z / d|^(m:ℝ)) B)
    (hg : ∀ᵐ z ∂U.law, |g z| ≤ H*(U.normalized n z)^dual m)
    (hv : Measurable f) (hw : Measurable g) :
    |∫ z, f z * g z ∂U.law| ≤ d*H*pairCost P μ D.T m B := by
  have hh := ((U.normalized_budget n hn hi).add hf).scale (mul_nonneg hd.le hH)
  have he := hh.dominate (hv.mul hw).aestronglyMeasurable (by
    filter_upwards [U.paid_values,hg] with z hz h
    let A := U.normalized n z+|f z/d|^(m:ℝ)
    have ha := one_pos.trans_le (U.point_bounds n hz).1.cost
    have hu : U.normalized n z ≤ A := le_add_of_nonneg_right (by positivity)
    have hp := ha.trans_le hu
    have hx := Gain.conjugate hm hp (show |f z/d|^(m:ℝ) ≤ A from le_add_of_nonneg_left ha.le)
    have hy := h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow ha.le hu (Gain.dual_pos hm).le) hH)
    rw [Pi.mul_apply,abs_mul,show |f z| = d * |f z/d| by rw [abs_div,abs_of_pos hd,mul_div_cancel₀ _ hd.ne']]
    calc
      _ ≤ d * |f z/d| * (H*A^dual m) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = d*H*(|f z/d| * A^dual m) := by ring
      _ ≤ d*H*A := mul_le_mul_of_nonneg_left hx (by positivity))
  exact he.2.trans (mul_le_mul_of_nonneg_left ((add_le_add (le_abs_self _) (le_abs_self _)).trans
    (le_add_of_nonneg_right zero_le_one)) (mul_nonneg hd.le hH))

theorem square_integrable (hm : 2 < (m:ℝ)) (hd : 0 < d)
    (hf : Budget U.law (fun z => |f z / d|^(m:ℝ)) B) (hv : Measurable f) :
    MemLp f 2 U.law := by
  refine (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr ?_
  refine ((U.one_budget.integrable.fun_add hf.integrable).const_mul (d^2)).mono'
    (hv.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),show f z^2 = d^2 * |f z/d|^2 by
    rw [sq_abs,← mul_pow,mul_div_cancel₀ _ hd.ne']]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
  rcases le_total |f z/d| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  rw [← rpow_natCast]
  exact (rpow_le_rpow_of_exponent_le h (by simpa only [Nat.cast_ofNat] using hm.le)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem flux_budget (hb : Budget U.law (U.toll m) B) :
    Budget U.law (fun z => |U.J z/1|^(m:ℝ)) B := by
  have h := hb.dominate ((U.J_meas.div_const 1).norm.pow_const (m:ℝ)).aestronglyMeasurable (by
    filter_upwards with z
    rw [Real.norm_eq_abs,div_one,Real.rpow_natCast,abs_of_nonneg (by positivity),toll]
    exact le_add_of_nonneg_left (by positivity))
  simpa only [Real.norm_eq_abs] using
    (show Budget U.law (fun z => ‖U.J z/1‖^(m:ℝ)) B from
      ⟨h.1,(le_abs_self _).trans h.2⟩)
end Quadratic.Construction
end
end LSV.Calibration.CIR
