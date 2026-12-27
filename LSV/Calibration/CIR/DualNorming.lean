/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualTransfer

/-!
# Continuous norming tests for real conjugate exponents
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

variable {V : Flow} {q : ℝ}

def duality (p x : ℝ) := (max x 0)^(p-1) - (max (-x) 0)^(p-1)

theorem dual_exact (h : p.HolderConjugate q) (x : ℝ) :
    x*duality p x = |x|^p ∧ |duality p x|^q = |x|^p := by
  have hp := (holderConjugate_iff.mp h).1
  have he (y : ℝ) (hy : 0 ≤ y) : y*y^(p-1) = y^p := by
    conv_lhs => lhs; rw [← rpow_one y]
    rw [← rpow_add_of_nonneg hy one_pos.le (by linarith),show 1+(p-1) = p by ring]
  have hh (y : ℝ) (hy : 0 ≤ y) : (y^(p-1))^q = y^p := by
    rw [← rpow_mul hy,show (p-1)*q = p by linarith [h.mul_eq_add]]
  have hz : (0:ℝ)^(p-1) = 0 := zero_rpow (by linarith)
  unfold duality
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),hz,sub_zero,
      abs_of_nonneg hx,abs_of_nonneg (by positivity)]
    exact ⟨he _ hx,hh _ hx⟩
  have hhx := neg_nonneg.mpr hx
  rw [max_eq_right hx,max_eq_left hhx,hz,zero_sub,abs_of_nonpos hx,abs_neg,
    abs_of_nonneg (by positivity),mul_neg,← neg_mul]
  exact ⟨he _ hhx,hh _ hhx⟩

def norming (f : Field) (hf : Continuous f) (hp : 1 < p) (c : ℝ) : Test where
  toFun z := c*duality p (f z)
  continuous_toFun := by
    have hc := hf.comp (continuous_subtype_val (p := fun z => z ∈ domain))
    exact continuous_const.mul (((hc.max continuous_const).rpow_const
      (fun _ => Or.inr (sub_nonneg.mpr hp.le))).sub
      ((hc.neg.max continuous_const).rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp.le))))

theorem near_test (h : p.HolderConjugate q) {c : ℝ} (hc : 0 ≤ c)
    (hx : |y-c*duality p x| < ε) :
    c*|x|^p - ε*|x| ≤ x*y ∧ |y|^q ≤ (2:ℝ)^q*(c^q*|x|^p + ε^q) := by
  have he := (abs_nonneg _).trans hx.le
  obtain ⟨hi,hj⟩ := dual_exact h x
  constructor
  · have hh := neg_le_abs (x*(y-c*duality p x))
    rw [abs_mul] at hh
    rw [← hi]
    linarith only [hh,mul_le_mul_of_nonneg_left hx.le (abs_nonneg x)]
  let d := |c*duality p x|
  have hd : 0 ≤ d := abs_nonneg _
  have hr : d^q = c^q*|x|^p := by
    rw [show d = _ from abs_mul c (duality p x),abs_of_nonneg hc,
      mul_rpow hc (abs_nonneg _),hj]
  have hk : |y| ≤ 2*max d ε := by
    have hz := abs_sub_abs_le_abs_sub y (c*duality p x)
    change |y| - d ≤ _ at hz
    linarith only [hz,hx,le_max_left d ε,le_max_right d ε]
  refine (rpow_le_rpow (abs_nonneg _) hk h.symm.pos.le).trans ?_
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← hr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases max_choice d ε with hh|hh <;> rw [hh]
  · exact le_add_of_nonneg_right (by positivity)
  exact le_add_of_nonneg_left (by positivity)

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
