/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingLevels

/-!
# A first crossing forces a nearby coarser level to have small absolute mass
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

open SmoothCut (L U θ C)
variable {i j n l : ℕ}

namespace Orders
variable (R : Orders ν b) {Q : Profile ν}


def Cross (n j : ℕ) (f : ℕ → ℝ) : Prop :=
  n < j ∧ R.height*f n ≤ radius j^R.α*f j ∧
  ∀ i, n ≤ i → i < j → radius i^R.α*f i ≤ 2*R.height*f n

theorem contrast (h : R.Cross n j (L Q)) :
    L Q n ≤ radius j^R.α * L Q j :=
  (le_mul_of_one_le_left (positive Q n).le R.height_one).trans h.2.1

theorem height_test (h : R.Cross n j (L Q)) : n+R.gap < j := by
  by_contra! hle
  have hh := decreasing hle
  rw [multiply] at hh
  have hd := radius_pos R.gap
  have hr := radius_pos n
  have hs := radius_pos j
  have hc := compare_pos ν
  have h₀ : R.height * L Q n ≤ (compareCost ν*radius n/radius j)*L Q n :=
    h.2.1.trans ((mul_le_of_le_one_left (positive Q j).le
      (rpow_le_one hs.le (radius_le j) R.α_pos.le)).trans
        (compare_layers Q h.1.le).2)
  have he := le_of_mul_le_mul_right h₀ (positive Q n)
  rw [height,div_le_div_iff₀ hd hs] at he
  nlinarith only [he,mul_le_mul_of_nonneg_left hh hc.le,hs]

theorem comparison (h : R.Cross n j (L Q)) :
    n < j-R.gap ∧ j-R.gap < j ∧ L Q (j-R.gap) < 1/2 := by
  have ha := R.height_test h
  have hb := R.gap_pos
  have hh := (h.2.2 (j-R.gap) (by omega) (by omega)).trans
    (show 2*R.height*L Q n ≤ 2*(radius j^R.α*L Q j) by
      linarith only [h.2.1])
  have he : radius j = radius (j-R.gap)*radius R.gap := by
    rw [← multiply,Nat.sub_add_cancel (by omega)]
  rw [he,mul_rpow (radius_pos _).le (radius_pos _).le] at hh
  refine ⟨by omega,by omega,?_⟩
  have hc := R.gap_cost
  have hd := mul_le_mul_of_nonneg_left (SmoothCut.L_bounds Q j).2
    (rpow_nonneg (radius_pos R.gap).le R.α)
  apply lt_of_mul_lt_mul_left _ (rpow_nonneg (radius_pos (j-R.gap)).le R.α)
  nlinarith only [hh,mul_lt_mul_of_pos_left hc (rpow_pos_of_pos (radius_pos (j-R.gap)) R.α),
    mul_le_mul_of_nonneg_left hd (rpow_nonneg (radius_pos (j-R.gap)).le R.α)]

end Orders

end Truncated
end
end LSV.Calibration.CIR
