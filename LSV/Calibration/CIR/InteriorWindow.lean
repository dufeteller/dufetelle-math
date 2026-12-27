/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorTensor
import LSV.Calibration.CIR.CompensationSeparation

/-!
# Squared interior windows with controlled first and second derivatives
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


structure Cut (R : ℝ) where
  w : ℝ → ℝ
  reg : Regular w
  range : ∀ x, w x ∈ Icc (0:ℝ) 1
  support : ∀ x, w x ≠ 0 → |x|+2 ≤ R
  C : ℝ
  one : 1 ≤ C
  slope : ∀ x, |deriv w x| ≤ C
  energy : ∀ x, deriv w x ^ 2 ≤ C*w x
  second : ∀ x, |deriv (deriv w) x| ≤ C

open Compensation (mask mask_regular mask_range mask_support mask_eventually)

theorem cut_exists (a b : ℝ) (n : ℕ) (ha : -R+2 ≤ a) (hb : b+2 ≤ R) :
    ∃ B : Cut R, B.w = fun x => mask a b n x * mask a b n x := by
  let f := mask a b n
  have hf : Regular f := mask_regular a b n
  have hh : Regular (fun x => f x * f x) := ⟨hf.1.mul hf.1,hf.2.mul_right⟩
  obtain ⟨A,hA⟩ := hf.slope.bound
  obtain ⟨B,hB⟩ := hh.slope.bound
  obtain ⟨C,hC⟩ := hh.slope.slope.bound
  let K := max 1 (max B (max (4*A^2) C))
  have hk : 4*A^2 ≤ K := by unfold K; exact le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  refine ⟨⟨_,hh,fun x => ?_,fun x hx => ?_,K,le_max_left ..,fun x =>
    (show |deriv (fun z => f z*f z) x| ≤ B from hB x).trans
      (le_max_of_le_right (le_max_left ..)),fun x => ?_,fun x =>
    (show |deriv (deriv (fun z => f z*f z)) x| ≤ C from hC x).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))⟩,rfl⟩
  · have hx : f x ∈ Icc (0:ℝ) 1 := mask_range a b n x
    exact ⟨mul_self_nonneg _,(mul_le_mul_of_nonneg_right hx.2 hx.1).trans (by simpa using hx.2)⟩
  · obtain ⟨hl,hr⟩ := mask_support a b n (subset_tsupport _ (left_ne_zero_of_mul hx))
    exact (le_sub_iff_add_le.mp (abs_le.mpr ⟨by linarith,by linarith⟩))
  · have hd := (hf.1.differentiable (by simp) x).hasDerivAt
    have hu : deriv f x ^ 2 ≤ A^2 := sq_le_sq.mpr ((hA x).trans (le_abs_self _))
    erw [(hd.mul hd).deriv]
    convert mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)).trans hk)
      (mul_self_nonneg (f x)) using 1
    ring

structure Window (P : Parameters) (R : ℝ) where
  f : Cut R
  h : Cut R
  pos : interior h.w
  rad : 0 ≤ R
  b : ℝ → ℝ
  meas : Measurable b
  bound : ∃ K, ∀ y, ‖b y‖ ≤ K
  eq : ∀ y, coordinate P y ∈ tsupport h.w → b y = drift P y

theorem window_exists (P : Parameters) (k n : ℕ) :
    ∃ W : Window P (k+2),
      W.f.w = (fun x => mask (-(k:ℝ)) k n x*mask (-(k:ℝ)) k n x) ∧
      W.h.w = fun x => mask (Compensation.Window.margin k) k n x*
        mask (Compensation.Window.margin k) k n x := by
  have hp := Compensation.Window.margin_pos k
  obtain ⟨f,hf⟩ := cut_exists (R := (k:ℝ)+2) (-(k:ℝ)) k n (by linarith) le_rfl
  obtain ⟨h,hh⟩ := cut_exists (R := (k:ℝ)+2) (Compensation.Window.margin k) k n
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) le_rfl
  have hi : interior h.w := by
    rw [hh]
    exact tsupport_mul_subset_left.trans ((mask_support _ _ _).trans
      (fun _ hx => hp.trans_le hx.1))
  obtain ⟨b,hb,hc,he⟩ := bounded_drift P h.reg hi
  exact ⟨⟨f,h,hi,by positivity,b,hb,hc,he⟩,hf,hh⟩

end InteriorDensity


end
end LSV.Calibration.CIR
