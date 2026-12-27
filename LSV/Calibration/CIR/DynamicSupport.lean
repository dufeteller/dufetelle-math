/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicBins
import LSV.Calibration.CIR.BinDifference

/-!
# Support of each bin and its inverse-moment cost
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


def band (z : ℝ × ℝ) :=
  (radius i)⁻¹ ≤ 3*U.ratio n z ∧ U.ratio n z ≤ 2*(radius i)⁻¹

def region (z : ℝ × ℝ) := U.band n i z ∨ U.band (n+1) i z

def inverseCost (p : ℝ) (z : ℝ × ℝ) := (3*C P.ν)^p*U.ℒ z^(-p)

theorem off_band (hz : U.Values z) (he : ¬ U.band n i z) :
    Bin.f i (log (U.ratio n z)) = 0 ∧ deriv (Bin.f i) (log (U.ratio n z)) = 0 ∧
      deriv (deriv (Bin.f i)) (log (U.ratio n z)) = 0 := by
  apply Bin.vanishes i (U.ratio_bounds n hz).1
  unfold band at he
  exact or_iff_not_imp_left.mpr fun h => not_le.mp fun h' => he ⟨le_of_not_gt h,h'⟩

theorem jump_region (hz : U.Values z) (he : U.jump n i z ≠ 0) : U.region n i z := by
  by_contra hv
  obtain ⟨ha,hb⟩ := not_or.mp hv
  exact he (by rw [jump,piece,piece,(U.off_band n i hz ha).1,(U.off_band (n+1) i hz hb).1,
      mul_zero,mul_zero,sub_self])

theorem band_inverse (hp : 0 ≤ p) (hz : U.Values z) (he : U.band n i z) :
    ((radius i)⁻¹)^p ≤ U.inverseCost p z := by
  have hc := SmoothCut.pos P.ν
  have hl := (U.ℒ_bounds hz.fibre).1
  refine Dynamic.inverse_level (by positivity) hl hp (inv_pos.mpr (radius_pos i)) ?_
  have h := mul_le_mul_of_nonneg_right he.1 hl.le
  rw [ratio,mul_assoc,div_mul_cancel₀ _ hl.ne'] at h
  exact h.trans (mul_le_mul_of_nonneg_left (U.layer_bounds n hz).1.2 (by norm_num))

theorem region_inverse (hp : 0 ≤ p) (hz : U.Values z) (he : U.region n i z) :
    ((radius i)⁻¹)^p ≤ U.inverseCost p z :=
  he.elim (U.band_inverse n i hp hz) (U.band_inverse (n+1) i hp hz)

theorem inverse_budget (h : U.InverseMoment p K) :
    Budget U.law (U.inverseCost p) (((3*C P.ν)^p*K)*U.N) := by
  have hc := SmoothCut.pos P.ν
  rw [mul_assoc]
  exact Dynamic.Budget.scale h (by positivity)

theorem ratio_motion (hz : U.Values z) :
    U.layer n z * |log (U.ratio (n+1) z) - log (U.ratio n z)| ≤
      18*C P.ν * |U.layer (n+1) z - U.layer n z| := by
  obtain ⟨Q,_,_,he,_⟩ := hz.profile
  have ht := (SmoothCut.L_comparable Q n).2
  rw [he,he] at ht
  have ha := (U.layer_bounds (n+1) hz).1.1
  have hb := (U.layer_bounds n hz).1.1
  have hl := (U.ℒ_bounds hz.fibre).1
  rw [ratio,ratio,log_div ha.ne' hl.ne',log_div hb.ne' hl.ne',sub_sub_sub_cancel_right]
  exact Bin.movement ha hb (by linarith [SmoothCut.one_le P.ν]) ht

theorem jump_motion (hz : U.Values z) :
    |U.jump n i z| ≤ (1+18*C P.ν)*(3*Bin.K*width P n)*|U.layer (n+1) z-U.layer n z| :=
  Bin.localized i (width_one P n) (U.log_size n (.inr rfl) hz) (U.log_size n (.inl rfl) hz)
    (U.layer_bounds n hz).1.1.le (U.ratio_motion n hz)

end Quadratic.Construction
end
end LSV.Calibration.CIR
