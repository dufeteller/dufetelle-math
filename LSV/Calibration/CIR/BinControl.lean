/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.BinPartition

/-!
# Support and uniform derivative bounds for the translated smooth masks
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


theorem constant_derivatives {g : ℝ → ℝ} (h : g =ᶠ[𝓝 x] fun _ => a) :
    deriv g x = 0 ∧ deriv (deriv g) x = 0 := by
  have hh : deriv g =ᶠ[𝓝 x] fun _ => 0 :=
    (h.deriv).trans (Eventually.of_forall fun _ => deriv_const _ _)
  exact ⟨hh.eq_of_nhds,hh.deriv_eq.trans (deriv_const _ _)⟩

theorem vanishes (hx : 1/3 ≤ x)
    (h : 3*x < (radius i)⁻¹ ∨ 2*(radius i)⁻¹ < x) :
    f i (log x) = 0 ∧ deriv (f i) (log x) = 0 ∧ deriv (deriv (f i)) (log x) = 0 := by
  have hx' : 0 < x := by linarith
  have hr := inv_pos.mpr (radius_pos i)
  have he : f i =ᶠ[𝓝 (log x)] fun _ => 0 := by
    rcases h with ha|ha
    · have hn : i ≠ 0 := by
        intro h₀
        simp [h₀,radius] at ha
        linarith
      have hh := log_lt_log (by positivity : 0 < 2*x) (show 2*x < (radius i)⁻¹ by linarith)
      rw [log_mul (by norm_num) hx'.ne',← shift] at hh
      filter_upwards [gt_mem_nhds (show log x < shift i - log 2 by linarith)] with y hy
      simp only [f,mask,left _ (show y-shift i ≤ -log 2 by linarith),
        hn,decide_false,Bool.false_eq_true,ite_false,mul_zero]
    have hh := log_lt_log (by positivity : 0 < 2*(radius i)⁻¹) ha
    rw [log_mul (by norm_num) hr.ne',← shift] at hh
    filter_upwards [lt_mem_nhds hh] with y hy
    rw [f,mask,right _ (by linarith : log 2 ≤ y-shift i),mul_zero]
  exact ⟨he.eq_of_nhds,constant_derivatives he⟩

theorem uniform_shape (c : Bool) : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℝ,
    |shape c x| ≤ K ∧ |deriv (shape c) x| ≤ K ∧ |deriv (deriv (shape c)) x| ≤ K := by
  have hd := (contDiff_infty_iff_deriv.mp (shape_smooth c)).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  have hc := (((shape_smooth c).continuous.abs.add hd.continuous.abs).add he.continuous.abs)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -log 2) (b := log 2)).exists_bound_of_continuousOn hc.continuousOn
  have hp := le_max_left (1:ℝ) K
  refine ⟨max 1 K,hp,fun x => ?_⟩
  rcases lt_or_ge x (-log 2) with h|h
  · have hh := constant_derivatives (g := shape c) (x := x)
      ((gt_mem_nhds h).mono fun _ hz => left c (le_of_lt hz))
    rw [left c h.le,hh.1,hh.2,abs_zero]
    split <;> norm_num
  rcases le_or_gt x (log 2) with h'|h'
  · have hh := (le_abs_self _).trans ((hK x ⟨h,h'⟩).trans (le_max_right 1 _))
    simp only [Pi.add_apply] at hh
    have hu := abs_nonneg (shape c x)
    have hv := abs_nonneg (deriv (shape c) x)
    have hw := abs_nonneg (deriv (deriv (shape c)) x)
    exact ⟨by linarith,by linarith,by linarith⟩
  have hh := constant_derivatives (g := shape c) (x := x)
    ((lt_mem_nhds h').mono fun _ hz => right c (le_of_lt hz))
  rw [right c h'.le,hh.1,hh.2,abs_zero]
  exact ⟨zero_le_one.trans hp,zero_le_one.trans hp,zero_le_one.trans hp⟩

def K := max (uniform_shape true).choose (uniform_shape false).choose
theorem K_one : 1 ≤ K := (uniform_shape true).choose_spec.1.trans (le_max_left ..)

theorem shape_uniform (c : Bool) (x : ℝ) :
    |shape c x| ≤ K ∧ |deriv (shape c) x| ≤ K ∧ |deriv (deriv (shape c)) x| ≤ K := by
  have hk : (uniform_shape c).choose ≤ K := by cases c; exact le_max_right ..; exact le_max_left ..
  obtain ⟨ha,hb,hc⟩ := (uniform_shape c).choose_spec.2 x
  exact ⟨ha.trans hk,hb.trans hk,hc.trans hk⟩

end Bin
end
end LSV.Calibration.CIR
