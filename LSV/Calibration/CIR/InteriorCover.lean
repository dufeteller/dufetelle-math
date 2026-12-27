/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorWindow

/-!
# A countable exhaustion in the constant diffusion coordinate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open Tensor (Regular)
open FirstMoment.Young (coordinate view)
variable {P : Parameters} {D : Market} {n : ℕ} {a s X Y : ℝ}

namespace Window
variable (W : Window P R)


def weight (z : Cell) := W.f.w z.1 * W.h.w (coordinate P z.2)

theorem weight_cont : Continuous W.weight :=
  (W.f.reg.1.continuous.comp continuous_fst).mul
    (W.h.reg.1.continuous.comp (continuous_snd.comp (FirstMoment.Young.view_cont P)))

theorem weight_range (z : Cell) : W.weight z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := W.f.range z.1
  obtain ⟨hu,hv⟩ := W.h.range (coordinate P z.2)
  exact ⟨mul_nonneg hl hu,(mul_le_mul hr hv hu zero_le_one).trans_eq (one_mul _)⟩

theorem inner {B : Cut R} (hx : B.w x ≠ 0) : ∀ y, dist x y < 1 → y ∈ Icc (-R) R := by
  intro y hy
  rw [Real.dist_eq,abs_lt] at hy
  have ha := abs_le.mp (le_sub_iff_add_le.mpr (B.support x hx))
  constructor <;> linarith

theorem side (B : Cut R) (n : ℕ) (x : ℝ) (hy : y = -R ∨ y = R) :
    B.w x*bump n (x-y) = 0 := by
  by_cases hx : B.w x = 0
  · rw [hx,zero_mul]
  have ha := abs_le.mp (le_sub_iff_add_le.mpr (B.support x hx))
  rw [bump_zero _ (by
    rw [Real.dist_eq,le_abs]
    rcases hy with rfl | rfl
    · left; linarith
    · right; linarith),mul_zero]

theorem weight_inside {z : Cell} (hz : W.weight z ≠ 0) :
    inside R (view P z) := by
  intro p hp
  rw [Prod.dist_eq,max_lt_iff] at hp
  exact ⟨inner (B := W.f) (left_ne_zero_of_mul hz) _ hp.1,
    inner (B := W.h) (right_ne_zero_of_mul hz) _ hp.2⟩

open Compensation (mask_eventually)
open Compensation.Window (margin)

def exhaust (P : Parameters) (k n : ℕ) := (window_exists P k n).choose

theorem cover (P : Parameters) (x : ℝ) (hy : 0 < y) :
    ∃ k n, (exhaust P k n).weight (x,y) = 1 := by
  let s := coordinate P y
  have hs : 0 < s := by
    have := P.hs
    unfold s coordinate
    positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max |x| (max s (1/s)))
  simp only [max_lt_iff] at hk
  have hx : x ∈ Ioo (-(k:ℝ)) k := abs_lt.mp hk.1
  have he : s ∈ Ioo (margin k) k := by
    refine ⟨?_,hk.2.1⟩
    rw [margin,div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hs).mp hk.2.2]
  obtain ⟨n,hn,hm⟩ := ((mask_eventually hx).and (mask_eventually he)).exists
  obtain ⟨hf,hh⟩ := (window_exists P k n).choose_spec
  refine ⟨k,n,?_⟩
  simp only [weight,exhaust,hf,hh,hn,show coordinate P y = s from rfl,hm,one_mul]

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
