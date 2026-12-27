/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Transition

/-!
# Two-sided first-order control of the affine Laplace kernel
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation
namespace Transition
variable {ν c d r s y b a : ℝ} {μ η : Measure ℝ}


def exponent (c b ν s : ℝ) := ν*log (1+c*s) + b*s/(1+c*s)

theorem exponent_bounds (hc : 0 < c) (hb : 0 ≤ b) (hn : 0 < ν) (hs : 0 < s) :
    (ν*c+b)*s/(1+c*s) ≤ exponent c b ν s ∧ exponent c b ν s ≤ (ν*c+b)*s := by
  have hp : 0 < 1+c*s := by positivity
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have hl' : c*s/(1+c*s) ≤ log (1+c*s) := by
    rw [show c*s/(1+c*s) = 1-(1+c*s)⁻¹ by field_simp;ring]
    linarith
  have hu : log (1+c*s) ≤ c*s := by linarith [log_le_sub_one_of_pos hp]
  unfold exponent
  rw [add_mul,add_div,mul_assoc ν, mul_div_assoc]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hl' hn.le) le_rfl,
    add_le_add (mul_le_mul_of_nonneg_left hu hn.le)
      (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))⟩

theorem one_minus (hc : 0 < c) (hb : 0 ≤ b) (hn : 0 < ν) (hs : 0 < s) :
    (ν*c+b)*s/(1+(c+(ν*c+b))*s) ≤ 1 - laplaceKernel c b ν s ∧
    1 - laplaceKernel c b ν s ≤ (ν*c+b)*s := by
  let u := exponent c b ν s
  have hp : 0 < 1+c*s := by positivity
  have he : laplaceKernel c b ν s = exp (-u) := by
    rw [laplaceKernel,rpow_def_of_pos hp,← exp_add]
    unfold u exponent
    congr 1
    ring
  obtain ⟨hl,hu⟩ := exponent_bounds hc hb hn hs
  rw [he]
  refine ⟨?_,by change u ≤ _ at hu; linarith only [hu,add_one_le_exp (-u)]⟩
  have hv : 1 + (ν*c+b)*s/(1+c*s) ≤ exp u :=
    (add_le_add_right hl 1).trans (by rw [add_comm];exact add_one_le_exp _)
  have hh := inv_anti₀ (by positivity : 0 < 1 + (ν*c+b)*s/(1+c*s)) hv
  rw [exp_neg]
  refine (le_sub_comm.mpr (hh.trans ?_))
  refine le_of_eq ?_
  have hq : 0 < 1+(c+(ν*c+b))*s := by positivity
  field_simp
  ring

theorem kernel_difference (hc : 0 < c) (hb : 0 ≤ b) (hn : 0 < ν) (hs : 0 < s) :
    1 - 2*laplaceKernel c b ν s + laplaceKernel c b ν (2*s) ≤
      s^2 * (4*(c+(ν*c+b))^2) := by
  have hl := (one_minus hc hb hn (mul_pos two_pos hs)).1
  have hu := (one_minus hc hb hn hs).2
  let A := ν*c+b
  have hh : A*(2*s) - A*(2*s)/(1+(c+A)*(2*s)) ≤ s^2*(4*(c+A)^2) := by
    have ha : 0 < A := by unfold A; positivity
    have hp : 0 < 1+(c+A)*(2*s) := by positivity
    rw [sub_le_comm,le_div_iff₀ hp]
    have h₁ := mul_nonneg (show 0 ≤ c*(c+A) by positivity) (sq_nonneg s)
    have h₂ : 0 ≤ s^3*(c+A)^3 := by positivity
    linarith only [h₁,h₂]
  change _ ≤ s^2*(4*(c+A)^2)
  unfold A at *
  linarith only [hl,hu,hh]

end Transition
end
end LSV.Calibration.CIR
