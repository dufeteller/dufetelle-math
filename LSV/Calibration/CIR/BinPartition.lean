/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicBoundary

/-!
# Finite smooth partitions of the log ratios at dyadic levels
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open Flux (radius radius_pos radius_le)
namespace Bin
variable {x y a b r ν : ℝ} (i : ℕ)


def shift := log (radius i)⁻¹
def step (x : ℝ) := smoothTransition (x/log 2)
def shape (first : Bool) (x : ℝ) := (if first then 1 else step (x+log 2)) - step x
def mask (x : ℝ) := shape (decide (i = 0)) (x-shift i)
def f (x : ℝ) := x*mask i x

theorem positive : 0 < log 2 := log_pos (by norm_num)
theorem shift_zero : shift 0 = 0 := by simp [shift,radius]

theorem shift_next : shift (i+1) = shift i+log 2 := by
  rw [shift,shift,SmoothCut.next,log_inv,log_inv,log_div (radius_pos _).ne' (by norm_num)]
  ring

theorem shift_eq : shift i = (i:ℝ)*log 2 := by
  induction i with
  | zero => simp [shift_zero]
  | succ i ih => rw [shift_next,ih,Nat.cast_succ]; ring

theorem step_smooth : ContDiff ℝ ∞ step :=
  (smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.div_const _)

theorem shape_smooth (c : Bool) : ContDiff ℝ ∞ (shape c) := by
  unfold shape
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · exact (step_smooth.comp (contDiff_id.add contDiff_const)).sub step_smooth
  exact contDiff_const.sub step_smooth

theorem mask_smooth : ContDiff ℝ ∞ (mask i) :=
  (shape_smooth _).comp (contDiff_id.sub contDiff_const)

theorem smooth : ContDiff ℝ ∞ (f i) := contDiff_id.mul (mask_smooth i)

theorem step_left (hx : x ≤ 0) : step x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx positive.le)

theorem step_right (hx : log 2 ≤ x) : step x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div positive).mpr hx)

theorem left (c : Bool) (hx : x ≤ -log 2) : shape c x = if c then 1 else 0 := by
  rw [shape,step_left (by linarith : x+log 2 ≤ 0),step_left (by linarith [positive] : x ≤ 0),sub_zero]

theorem right (c : Bool) (hx : log 2 ≤ x) : shape c x = 0 := by
  rw [shape,step_right (by linarith [positive] : log 2 ≤ x+log 2),step_right hx,ite_self,sub_self]

theorem split (x : ℝ) :
    (∑ j ∈ Finset.range (i+1), f j x) = x*(1-step (x-shift i)) := by
  induction i with
  | zero => simp [f,mask,shape]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,f,mask,shape,shift_next,
      show x-(shift j+log 2)+log 2 = x-shift j by ring]
    simp only [Nat.succ_ne_zero,decide_false,Bool.false_eq_true,ite_false]
    ring

theorem partition (hx : x ≤ shift i) :
    (∑ j ∈ Finset.range (i+1), f j x) = x := by
  rw [split,step_left (sub_nonpos.mpr hx),sub_zero,mul_one]

theorem count (x : ℝ) : ∃ n : ℕ, x ≤ shift n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (x/log 2)
  exact ⟨n,by rw [shift_eq];exact ((div_lt_iff₀ positive).mp hn).le⟩

end Bin
end
end LSV.Calibration.CIR
