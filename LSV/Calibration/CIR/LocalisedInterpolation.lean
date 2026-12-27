/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedBounds
import LSV.Calibration.CIR.DynamicCharge
import LSV.Calibration.CIR.DynamicReaction

/-!
# Interpolating the two mass ratio bounds in (72) for the source
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le radius_limit)
namespace Truncated
variable {ν b r t x y α d p : ℝ} {k : ℕ}

variable {s T A B E I X M J L V G F : ℝ}


def sourcePower (α : ℝ) := -((1+α)/2)

theorem power_square (hs : 0 < s) : (s^sourcePower α)^2 = s^(-α)/s := by
  rw [← rpow_mul_natCast hs.le,Nat.cast_ofNat,sourcePower,
    show -((1+α)/2)*2 = -α-1 by ring,rpow_sub_one hs.ne']

theorem ratio_interpolate (hs : 0 < s) (hr : 0 < r)
    (ht : 0 ≤ T) (ha : 0 ≤ A) (hh : T ≤ A*min (r/s) (s^(-α))) :
    T/√r ≤ A*s^sourcePower α := by
  rw [mul_min_of_nonneg _ _ ha,le_min_iff] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,sq_sqrt hr.le,mul_pow,power_square hs,div_le_iff₀ hr,sq]
  exact (mul_le_mul hh.1 hh.2 ht (by positivity)).trans_eq (by ring)

theorem reaction_loss (hs : 0 < s) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : 0 ≤ T) (ha : 0 ≤ A) (hh : T ≤ A*min (r/s) (s^(-α)))
    (hi : 0 ≤ I) (he : 1 ≤ E) (hu : I ≤ E) :
    T*(1+√(I/r)) ≤ 2*A*s^sourcePower α*E := by
  have hn := ratio_interpolate hs hr ht ha hh
  have hm := sqrt_le_one.mpr hr'
  have hb : √I ≤ E := (sqrt_le_iff).mpr ⟨zero_le_one.trans he,
    hu.trans (by nlinarith only [he])⟩
  have hf := mul_le_mul hn (add_le_add (hm.trans he) hb) (by positivity) (by positivity)
  rw [Real.sqrt_div hi]
  have h₀ : T*(1+√I/√r) = T/√r*(√r+√I) := by
    have := sqrt_pos_of_pos hr
    field_simp
  rw [h₀]
  exact hf.trans_eq (by ring)

theorem rate_interpolate (hs : 0 < s) (hr : 0 < r) (hr' : r ≤ 1)
    (ha : 0 ≤ A) (hh : T ≤ A*min (r/s) (s^(-α))) :
    T/s ≤ A*(s^sourcePower α)^2 ∧ r*T/s ≤ A*(s^sourcePower α)^2 := by
  have h₀ := hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
  rw [power_square hs,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right h₀ hs.le,div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₀ hr.le).trans (mul_le_of_le_one_left (by positivity) hr')) hs.le⟩

end Truncated
end
end LSV.Calibration.CIR
