/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxScale

/-!
# Balancing the two exponents in (49) above the improved spatial threshold
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le loss loss_ge)
namespace Gain
variable {ν s p : ℝ} {m n j : ℕ}


def order (ν : ℝ) := max 1 ν
def delta (p : ℝ) := 1/2-1/p
def eta (ν p : ℝ) := 1/2+ν*delta p
def beta (ν p : ℝ) := 1/2+order ν/p

structure Choice (ν s : ℝ) (m : ℕ) where
  positive : 0 < ν
  regular : s ∈ Ioo (0:ℝ) 1
  large : 2 < (m:ℝ)
  horizon : ν < m
  b : ℝ
  price : beta ν m < b*s
  factor : b*(1-s) < eta ν m

theorem delta_pos (hp : 2 < p) : 0 < delta p :=
  sub_pos.mpr (one_div_lt_one_div_of_lt two_pos hp)

theorem beta_pos (hp : 0 < p) (ν : ℝ) : 0 < beta ν p := by
  have ho : 0 < order ν := lt_of_lt_of_le one_pos (le_max_left ..)
  unfold beta
  positivity

theorem eta_le (ν : ℝ) (hp : 2 < p) :
    eta ν p ≤ order ν*(1-1/p) := by
  have hd := delta_pos hp
  have ha := mul_le_mul_of_nonneg_right (show ν ≤ order ν from le_max_right ..) hd.le
  unfold eta
  unfold delta at *
  linarith only [ha,show 1 ≤ order ν from le_max_left ..]

theorem choose (hν : 0 < ν) (hs : s ∈ Ioo (1/(2+ν)) 1) :
    ∃ m : ℕ, Nonempty (Choice ν s m) := by
  have h₀ : 0 < s := lt_trans (by positivity) hs.1
  have h₁ := sub_pos.mpr hs.2
  have hd : 0 < (2+ν)*s-1 := by linarith [(div_lt_iff₀ (by positivity : 0 < 2+ν)).mp hs.1]
  obtain ⟨m,hm⟩ := exists_nat_gt (max (max 2 ν)
    (2*(order ν*(1-s)+ν*s)/((2+ν)*s-1)))
  obtain ⟨hh,hg⟩ := max_lt_iff.mp hm
  obtain ⟨hp,hu⟩ := max_lt_iff.mp hh
  have ht : 0 < (m:ℝ) := by linarith
  have hv : beta ν m*(1-s) < eta ν m*s := by
    unfold beta eta delta
    field_simp
    linarith only [(div_lt_iff₀ hd).mp hg]
  obtain ⟨b,hb,hb'⟩ := exists_between ((div_lt_div_iff₀ h₀ h₁).mpr hv)
  exact ⟨m,⟨hν,⟨h₀,hs.2⟩,hp,hu,b,(div_lt_iff₀ h₀).mp hb,(lt_div_iff₀ h₁).mp hb'⟩⟩

namespace Choice
variable (G : Choice ν s m)

theorem b_pos : 0 < G.b :=
  pos_of_mul_pos_left ((beta_pos (by linarith [G.large] : 0 < (m:ℝ)) ν).trans G.price)
    G.regular.1.le

def slot (n : ℕ) := ⌊(n:ℝ)*G.b⌋₊

theorem between (n : ℕ) :
    radius n^G.b ≤ radius (G.slot n) ∧ radius (G.slot n) ≤ 2*radius n^G.b := by
  have hb := G.b_pos
  have hf := Nat.floor_le (show 0 ≤ (n:ℝ)*G.b by positivity)
  have ht := Nat.lt_floor_add_one ((n:ℝ)*G.b)
  unfold radius slot
  rw [← rpow_natCast_mul (by norm_num),← rpow_natCast]
  constructor
  · exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hf
  have hu := rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) ht.le
  rw [rpow_add (by norm_num : (0:ℝ) < 1/2),rpow_one] at hu
  linarith

end Choice

end Gain


end
end LSV.Calibration.CIR
