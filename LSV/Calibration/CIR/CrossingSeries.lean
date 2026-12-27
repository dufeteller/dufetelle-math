/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingParts

/-!
# A summable majorant for the spatial pairing at the two cutoff indices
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
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)


def crossWeight (R : Orders P.ν b) (i : ℕ) :=
  (1+(i:ℝ))*radius i^(surplus b R.α R.k/2)

theorem crossWeight_pos : 0 < crossWeight R i :=
  mul_pos (by positivity) (rpow_pos_of_pos (radius_pos _) _)

theorem crossWeight_sum : Summable (crossWeight R) := by
  let a := (1/2:ℝ)^(surplus b R.α R.k/2)
  have ha : 0 < a := by unfold a; positivity
  have hb : a < 1 := rpow_lt_one (by norm_num) (by norm_num) (half_pos R.spatial)
  have hc := summable_geometric_of_lt_one ha.le hb
  have hd : Summable (fun n : ℕ => (n:ℝ)*a^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖a‖ < 1 by rw [Real.norm_of_nonneg ha.le]; exact hb)
  refine (hc.add hd).congr ?_
  intro n
  unfold crossWeight radius a
  rw [← rpow_natCast_mul (by norm_num),mul_comm (n:ℝ) (surplus b R.α R.k/2),
    rpow_mul_natCast (by norm_num)]
  ring

theorem productFee_scale :
    productFee P (n+i+1) * radius (n+i+1)^(surplus b R.α R.k/2) ≤
      productFee P 1*crossWeight R n*crossWeight R i := by
  have hk := one_pos.trans_le Bin.K_one
  have ht := stepLimit_pos P
  have he : productFee P (n+i+1) ≤ productFee P 1*(1+n)*(1+i) := by
    simp only [productFee,Nat.cast_add,Nat.cast_one]
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hi := Nat.cast_nonneg (α := ℝ) i
    nlinarith only [hn,hi,mul_nonneg hn hi,
      mul_nonneg (mul_nonneg hn hi) (show 0 ≤ stepLimit P*(Bin.K*2) by positivity)]
  have hh := rpow_le_rpow (radius_pos _).le
    (Truncated.decreasing (Nat.le_succ (n+i))) (half_pos R.spatial).le
  rw [Truncated.multiply,mul_rpow (radius_pos _).le (radius_pos _).le] at hh
  exact (mul_le_mul he hh (rpow_nonneg (radius_pos _).le _)
    (by have := productFee_pos P 1; positivity)).trans_eq (by unfold crossWeight; ring)

def dropFee (R : Orders P.ν b) (B H : ℝ) :=
  productFee P 1 * √(slopeCharge P * charge64 R B H)

theorem dropFee_pos : 0 < dropFee R B H :=
  mul_pos (productFee_pos _ _) (sqrt_pos_of_pos (mul_pos (slopeCharge_pos _) (charge64_pos _)))

theorem dropped_bound (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    |U.droppedTerm R n i| ≤
      dropFee R B H * U.N^((1+R.exponent)/2) * crossWeight R n * crossWeight R i := by
  let j := n+i+1
  have hr := radius_pos j
  have hn := one_pos.trans_le U.one_le
  have hp := productFee_pos P j
  have hc := slopeCharge_pos P
  have ha : 0 < charge64 R B H := charge64_pos R
  let L := √(slopeCharge P * charge64 R B H)*U.N^((1+R.exponent)/2)
  have hl : 0 < L := by unfold L; positivity
  have h₀ : (2*(productFee P j*radius j^(surplus b R.α R.k/2)*L))^2 =
      U.N*(toll63 P j*(charge64 R B H*radius j^surplus b R.α R.k*U.N^R.exponent)) := by
    unfold L toll63
    simp only [mul_pow,sq_sqrt (mul_pos hc ha).le,← Real.rpow_mul_natCast hr.le,
      ← Real.rpow_mul_natCast hn.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      rpow_add hn,rpow_one]
    ring
  have h₁ := U.dropped_square R n i h ht
  change _ ≤ U.N*(toll63 P j*(charge64 R B H*radius j^surplus b R.α R.k*U.N^R.exponent)) at h₁
  rw [← h₀] at h₁
  have h₂ : |U.droppedTerm R n i| ≤ productFee P j*radius j^(surplus b R.α R.k/2)*L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [h₁]
  exact h₂.trans ((mul_le_mul_of_nonneg_right (productFee_scale R n i) hl.le).trans_eq
    (by unfold L dropFee; ring))
end Quadratic.Construction
end
end LSV.Calibration.CIR
