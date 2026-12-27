/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmoothPrimitive

/-!
# Scale-independent comparison bounds for the compensated family
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace SmoothCut
variable {ν r y x : ℝ}


theorem envelope (ν : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 2,
      |shape ν x| ≤ C ∧ |deriv (shape ν) x| ≤ C ∧ |deriv (deriv (shape ν)) x| ≤ C := by
  have hd := (contDiff_infty_iff_deriv.mp (smooth ν)).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  have hc := (((smooth ν).continuous.abs.add hd.continuous.abs).add he.continuous.abs)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 K,le_max_left ..,fun x hx => ?_⟩
  have hh := (le_abs_self _).trans ((hK x hx).trans (le_max_right 1 _))
  simp only [Pi.add_apply] at hh
  exact ⟨by linarith [abs_nonneg (deriv (shape ν) x),abs_nonneg (deriv (deriv (shape ν)) x)],
    by linarith [abs_nonneg (shape ν x),abs_nonneg (deriv (deriv (shape ν)) x)],
    by linarith [abs_nonneg (shape ν x),abs_nonneg (deriv (shape ν) x)]⟩

def C (ν : ℝ) := (envelope ν).choose
theorem one_le (ν : ℝ) : 1 ≤ C ν := (envelope ν).choose_spec.1
theorem pos (ν : ℝ) : 0 < C ν := zero_lt_one.trans_le (one_le ν)

theorem far_deriv (ν : ℝ) (hx : 2 < x) :
    deriv (shape ν) x = 0 ∧ deriv (deriv (shape ν)) x = 0 := by
  have he : shape ν =ᶠ[𝓝 x] fun _ => 1 :=
    (lt_mem_nhds hx).mono fun _ hz => far ν hz
  have hd : deriv (shape ν) =ᶠ[𝓝 x] fun _ => 0 :=
    (he.deriv).trans (Eventually.of_forall fun _ => deriv_const _ _)
  exact ⟨hd.eq_of_nhds,hd.deriv_eq.trans (deriv_const _ _)⟩

theorem bounds (hn : 0 < ν) (hx : 0 ≤ x) :
    shape ν x ∈ Icc 0 (C ν) ∧ |deriv (shape ν) x| ≤ C ν ∧
      |deriv (deriv (shape ν)) x| ≤ C ν := by
  rcases le_or_gt x 2 with h|h
  · have hh := (envelope ν).choose_spec.2 x ⟨hx,h⟩
    exact ⟨⟨(by positivity : 0 ≤ x/3).trans (lower hn hx h),
      (le_abs_self _).trans hh.1⟩,hh.2⟩
  rw [far ν h,(far_deriv ν h).1,(far_deriv ν h).2,abs_zero]
  exact ⟨⟨zero_le_one,one_le ν⟩,(pos ν).le,(pos ν).le⟩

theorem shape_linear (hn : 0 < ν) (hx : 0 ≤ x) : shape ν x ≤ C ν * x := by
  rcases lt_or_ge x 1 with h|h
  · have he : shape ν =ᶠ[𝓝 0] fun y => y/3 + y/3/ν :=
      (gt_mem_nhds zero_lt_one).mono fun _ hy => near hy
    have hd := (hasDerivAt_id' (0:ℝ)).div_const 3
    have hb := (le_abs_self _).trans (bounds hn (le_refl 0)).2.1
    rw [he.deriv_eq,(hd.fun_add (hd.div_const ν)).deriv] at hb
    rw [near h]
    exact (by convert mul_le_mul_of_nonneg_right hb hx using 1; ring)
  exact (bounds hn hx).1.2.trans (le_mul_of_one_le_right (pos ν).le h)

theorem cut_bounds (hn : 0 < ν) (hr : 0 < r) (hy : 0 < y) :
    cut ν r y ∈ Icc 0 (C ν) ∧ cut ν r y ≤ (C ν/r)*y ∧
      y/(r+y) ≤ 3*cut ν r y ∧ cut ν r y ≤ 3*C ν*(y/(r+y)) := by
  have hp := div_pos hy hr
  have h₁ := (bounds hn hp.le).1
  have h₂ : cut ν r y ≤ C ν/r*y := (shape_linear hn hp.le).trans_eq (by ring)
  refine ⟨h₁,h₂,?_⟩
  rcases le_or_gt (y/r) 2 with h|h
  · have hu := lower hn hp.le h
    have hl := (div_le_iff₀ hr).mp h
    have hc := pos ν
    refine ⟨(div_le_div_of_nonneg_left hy.le hr (le_add_of_nonneg_right hy.le)).trans
      (by unfold cut; linarith),h₂.trans ?_⟩
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ ≤ C ν / r * y * (3*r) := by gcongr; linarith
      _ = _ := by field_simp
  have hl := (lt_div_iff₀ hr).mp h
  refine ⟨?_,h₁.2.trans ?_⟩
  · rw [cut,far ν h,div_le_iff₀ (by positivity)]
    linarith
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc]
  nlinarith [mul_pos (pos ν) hr, mul_lt_mul_of_pos_left hl (pos ν)]

end SmoothCut
end
end LSV.Calibration.CIR
