/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicSupport

/-!
# The localized density estimate (10.11) on the constructed sequence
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

variable (i : ℕ) {j : ℕ}


def scale (z : ℝ × ℝ) := √(1+U.I z+U.X z+U.J z^2)
def lag (P : Parameters) := (1+18*C P.ν)*(3*Bin.K*size P)*(2*√(C P.ν^2+2/P.ν^2))

theorem lag_pos (P : Parameters) : 0 < lag P := by
  have hc := SmoothCut.pos P.ν
  have hs := zero_lt_one.trans_le (size_one P)
  have hk := zero_lt_one.trans_le Bin.K_one
  have hn := P.positive
  unfold lag
  positivity

theorem scale_meas : Measurable U.scale :=
  (((measurable_const.add (U.energy.row_meas .factor)).add
    (U.energy.row_meas .price)).add (U.J_meas.pow_const 2)).sqrt

theorem scale_square (z : ℝ × ℝ) : U.scale z ^ 2 = 1+U.I z+U.X z+U.J z^2 := by
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hi : 0 ≤ U.I z := U.energy.row_positive _ _
  exact sq_sqrt (by positivity)

theorem scale_budget (hp : 1 < p) (hk : 0 < K)
    (hw : Budget U.law U.burden (K*U.N^(1/p))) :
    Budget U.law (fun z => U.scale z^2) ((mass D.T m+2+K)*U.N) := by
  have h := ((U.one_budget.add U.energy_budget.2).add U.energy_budget.1).add hw
  obtain ⟨hi,hb⟩ := h.dominate (U.scale_meas.pow_const 2).aestronglyMeasurable (by
    filter_upwards [U.ae_fibres] with z hz
    rw [abs_of_nonneg (sq_nonneg _),U.scale_square]
    exact add_le_add le_rfl (U.burden_lower hz).2)
  have ht := D.pos
  have hm : 0 < mass D.T m := by unfold mass; positivity
  have hn : U.N^(1/p) ≤ U.N :=
    Real.rpow_le_self_of_one_le U.one_le ((div_le_one (by linarith)).mpr hp.le)
  exact ⟨hi,(le_abs_self _).trans (hb.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hn hk.le,
      le_mul_of_one_le_right hm.le U.one_le]))⟩

theorem density_bound : ∀ᵐ z ∂U.law,
    |U.jump n i z| ≤ lag P * Λ n * √(radius n) * |U.scale z| * U.ω n z := by
  filter_upwards [U.paid_values,U.estimate_four n] with z hz hh
  have hc := SmoothCut.pos P.ν
  have hk := zero_lt_one.trans_le Bin.K_one
  have hw := zero_lt_one.trans_le (width_one P n)
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  have hi : 0 ≤ U.I z := U.energy.row_positive _ _
  have hr := radius_pos n
  have hu := (U.nearZero_bounds n hz).1
  have hb := U.ω_bounds n hz
  have hs : √(1+U.I z) ≤ |U.scale z| :=
    (sqrt_le_sqrt (show 1+U.I z ≤ 1+U.I z+U.X z+U.J z^2 by linarith [sq_nonneg (U.J z)])).trans
      (le_abs_self _)
  have he : √(U.nearZero n z) ≤ U.ω n z := (sqrt_le_iff).mpr ⟨hb.1.1,hb.2.1⟩
  have hf := (U.jump_motion n i hz).trans (mul_le_mul_of_nonneg_left hh.1 (by positivity))
  rw [sqrt_mul (by positivity),sqrt_mul hr.le] at hf
  refine hf.trans ?_
  calc
    _ ≤ (1+18*C P.ν)*(3*Bin.K*width P n)*
      (2*√(C P.ν^2+2/P.ν^2)*(√(radius n)*|U.scale z| *U.ω n z)) := by gcongr
    _ = _ := by unfold lag width; ring

theorem estimate_eleven (hp : 0 ≤ p) :
    Dynamic.Tuning.Localized p (lag P*Λ n*√(radius n)) (radius i)⁻¹
      (U.jump n i) U.scale (U.ω n) (U.inverseCost p) U.law := by
  filter_upwards [U.paid_values,U.density_bound n i] with z hz hd
  have hc := SmoothCut.pos P.ν
  have hl := (U.ℒ_bounds hz.fibre).1
  exact ⟨by unfold inverseCost; positivity,(U.ω_bounds n hz).1,hd,
    fun he => U.region_inverse n i hp hz (U.jump_region n i hz he)⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
