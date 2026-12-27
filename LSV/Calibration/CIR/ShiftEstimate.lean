/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ShiftIdentity

/-!
# Pointwise comparison with two residuals and one averaged derivative
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open LSV.Interval (PriceDensity)
open V5 (Elliptic PriceEquation band scoreCost measurable_scoreCost)
open Flux (radius radius_pos radius_le)
namespace Morrey

variable {T p R d s B M L τ e x y t : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
  {q : PriceDensity T Q} {z : Pt} {a f g J : Field} {n : ℕ}

variable {D : V5.Data} {P : PriceDensity D.T Q} {δ : ℝ}


def increment (x : ℝ) (f : Field) : Field := fun z => translateX x f z - f z

def multiplier (s d : ℝ) := (2+(factor s d)⁻¹)*2^s

theorem factor_pos (hs : 0 < s) (hd : 0 < d) : 0 < factor s d :=
  div_pos (by positivity) (sub_pos.mpr (ratio_range hs).2)

theorem multiplier_pos (hs : 0 < s) (hd : 0 < d) : 0 < multiplier s d := by
  have := factor_pos hs hd
  unfold multiplier
  positivity

theorem bound_scalar (hs : 0 < s) (hd : 0 < d) (hτ : 0 < τ) (he : 0 < |e|)
    (hl : |e| ≤ radius n) (hu : radius n ≤ 2*|e|) {u v w F G : ℝ}
    (h : F = radius n^s*u - radius n^s*v + e*√τ*G)
    (hw : w = factor s d * √τ * (G / radius n^(s-1))) :
    |F| ≤ multiplier s d * |e|^s * max (max |u| |v|) |w| := by
  have hr := radius_pos n
  have hf := factor_pos hs hd
  let A := max (max |u| |v|) |w|
  have ha : 0 ≤ A := (abs_nonneg w).trans (le_max_right ..)
  have heq : e*√τ*G = e/radius n * radius n^s * (factor s d)⁻¹ * w := by
    rw [hw,rpow_sub hr,rpow_one]
    field_simp
  have hc : |e*√τ*G| ≤ radius n^s * (factor s d)⁻¹ * A := by
    rw [heq,abs_mul,abs_mul,abs_mul,abs_div,abs_of_pos hr,
      abs_of_pos (rpow_pos_of_pos hr _),abs_of_pos (inv_pos.mpr hf)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) ((div_le_one hr).mpr hl))
      (by positivity)) (le_max_right ..) (abs_nonneg _) (by positivity)
  have hu' : |u| ≤ A := le_max_of_le_left (le_max_left ..)
  have hv' : |v| ≤ A := le_max_of_le_left (le_max_right ..)
  rw [h,← mul_sub]
  refine (abs_add_le ..).trans ((add_le_add (show |radius n^s * (u-v)| ≤ radius n^s*(A+A) from ?_) hc).trans ?_)
  · rw [abs_mul,abs_of_pos (rpow_pos_of_pos hr _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hu' hv')) (by positivity)
  apply le_trans (le_of_eq (show _ = (2+(factor s d)⁻¹) * radius n^s * A by ring))
  unfold multiplier
  rw [mul_assoc (2+_) (2^s),← mul_rpow (by norm_num : (0:ℝ) ≤ 2) he.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hr.le hu hs.le) (by positivity)) ha

end Morrey

end
end LSV.Calibration.CIR
