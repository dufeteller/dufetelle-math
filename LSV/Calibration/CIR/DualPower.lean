/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualDensity
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Power tests for the time and space parts of the adjoint estimate
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}


def signed (p x : ℝ) := |x|^(p-2)*x

theorem signed_deriv (hp : 2 < p) (x : ℝ) :
    HasDerivAt (signed p) ((p-1)*|x|^(p-2)) x := by
  have he := sub_pos.mpr hp
  rcases lt_trichotomy 0 x with hx|hx|hx
  · have hh : (fun y : ℝ => y^(p-1)) =ᶠ[𝓝 x] signed p := by
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [signed,abs_of_pos hy,show p-1 = p-2+1 by ring,rpow_add hy,rpow_one]
    rw [abs_of_pos hx,show p-2=p-1-1 by ring]
    exact (Real.hasDerivAt_rpow_const (.inl hx.ne')).congr_of_eventuallyEq hh.symm
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero,abs_zero,zero_rpow he.ne',mul_zero]
    have hc : Continuous (fun t : ℝ => |t|^(p-2)) :=
      continuous_abs.rpow_const (fun _ => Or.inr he.le)
    have hh := hc.continuousWithinAt (x := 0) (s := {0}ᶜ)
    simp only [ContinuousWithinAt,abs_zero,zero_rpow he.ne'] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hu : t ≠ 0 := ht
    simp only [smul_eq_mul,zero_add,signed,mul_zero,sub_zero]
    field_simp
  have hh : (fun y : ℝ => -((-y)^(p-1))) =ᶠ[𝓝 x] signed p := by
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [signed,abs_of_neg hy,show p-1 = p-2+1 by ring,rpow_add (neg_pos.mpr hy),rpow_one]
    ring
  have hd := ((Real.hasDerivAt_rpow_const (x := -x) (p := p-1)
    (.inl (neg_pos.mpr hx).ne')).comp x (hasDerivAt_id' x).neg).neg
  rw [abs_of_neg hx,show p-2=p-1-1 by ring]
  simpa only [mul_neg_one,neg_neg] using hd.congr_of_eventuallyEq hh.symm

theorem power_smooth (h : 2 < p) : ContDiff ℝ 1 (fun t : ℝ => |t|^p) := by
  have hp : 1 < p := by linarith
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (hasDerivAt_abs_rpow x hp).differentiableAt,?_⟩
  have hh : deriv (fun t : ℝ => |t|^p) = fun t => p*|t|^(p-2)*t :=
    funext fun _ => (hasDerivAt_abs_rpow _ hp).deriv
  rw [hh]
  exact continuous_const.mul (continuous_abs.rpow_const (fun _ =>
    Or.inr (by linarith))) |>.mul continuous_id

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
