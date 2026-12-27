/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorTilt

/-!
# Control of the lower order source by the weighted price marginal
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
variable {P : Parameters} {D : Market} {a s X Y : ℝ}

namespace Window
variable (W : Window P R)

variable (J : Dynamics D) (n : ℕ) {p : Point} {z : Cell}


open ProbabilityTheory

theorem lower_bound {C : ℝ} (hc : 0 ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n p z,
      extra J n P C p z + |W.source J n p z| ≤
        L*(J.m p + J.r p*k n p z)*j P n p z := by
  obtain ⟨A,ha,hA⟩ := (W.dlow J).bound
  obtain ⟨B,hb,hB⟩ := (W.dhigh J).bound
  refine ⟨max (C+3*A) B,by positivity,fun n p z => ?_⟩
  have he := ep n p z
  have hk := kp n p z
  have hm := zero_le_one.trans (J.one p)
  have hr := J.rp p
  have hl : |W.low J p*e n p z| ≤ A*J.m p*3 := by
    rw [abs_mul,abs_of_nonneg he]
    exact mul_le_mul (hA p z) (rise_range _ _).2 he (mul_nonneg ha hm)
  have hh : |W.high J p*k n p z| ≤ B*(J.r p*k n p z) := by
    rw [abs_mul,abs_of_nonneg hk,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB p z) hk
  rw [extra,source,abs_mul,abs_of_nonneg (jp ..),← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (jp ..)
  rw [mul_add (max _ _)]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hr hk)))
  linarith only [mul_le_mul_of_nonneg_left (J.rm p) hc,hl,hh,
    abs_add_le (W.low J p*e n p z) (W.high J p*k n p z)]

structure Day (J : Dynamics D) (Q : Kernel ℝ Cell) (K t : ℝ) : Prop where
  good : ∀ᵐ b ∂Q t, J.good (t,b)
  int : sliceInt Q J.m t
  budget : (∫ b, J.m (t,b) ∂Q t) ≤ K
  price : ∀ n X, (∫ b, J.r (t,b)*bump n (b.1-X) ∂Q t) ≤ K

variable {Q : Kernel ℝ Cell} [IsMarkovKernel Q]

omit [IsMarkovKernel Q] in
theorem Day.test {J : Dynamics D} (h : Day J Q K t) (n : ℕ) (X : ℝ) :
    Integrable (fun b => J.r (t,b)*bump n (b.1-X)) (Q t) := by
  have hr : Dom J.r (fun p _ => J.r p) := Dom.scalar J.meas_r
    (fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (J.rp p)])
  exact (hr.mul (dk n)).relax.int h.int (X,0)

theorem integrated (K : ℝ) {C : ℝ} (hc : 0 ≤ C) :
    ∃ L : ℝ, ∀ n t, Day J Q K t → ∀ X,
      (∫ Y, avg Q (extra J n P C) (t,X,Y) + |avg Q (W.source J n) (t,X,Y)| ∂space R) ≤ L := by
  obtain ⟨L,hl,hL⟩ := W.lower_bound J hc
  refine ⟨L*(K+K),fun n t h X => ?_⟩
  have hh := h.test n X
  refine (Dom.total (P := P) (n := n) (dextra J n P C) (W.dsource J n) h.int
    ((h.int.fun_add hh).const_mul L)
    (ae_of_all _ fun b => mul_nonneg hl (add_nonneg (zero_le_one.trans (J.one _))
      (mul_nonneg (J.rp _) (entropyScalarKernel_nonnegative _ _))))
    (ae_of_all _ fun b Y => hL n (t,b) (X,Y))).trans ?_
  rw [integral_const_mul,integral_add h.int hh]
  exact mul_le_mul_of_nonneg_left (add_le_add h.budget (h.price n X)) hl

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
