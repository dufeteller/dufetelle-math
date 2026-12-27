/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.BergomiKernel

/-!
# Two-sided perturbations by a backward exponential mode
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

open LSV.Interval (Point Cylinder Profile UpperCut cutoff cutoff_antitone primitive primitive_bounds plateauTest)
open LSV.Interval.Clock (Paths)
open ProbabilityTheory
namespace Bergomi
variable {H : Inputs} {s t x y a b r c l : ℝ}


theorem dominated (H : Inputs) (a : ℝ) :
    ∃ (G : Barrier H) (C : ℝ), 0 ≤ C ∧ ∀ t ∈ Icc 0 H.T, ∀ y, mode H a (t,y)^2 ≤ C*G.u (t,y) := by
  let l := 1+2*|a| *exp (H.κ*H.T)
  have hl : 0 < l := by unfold l; positivity
  let c := 1+l^2/2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨background H hl,exp (c*H.T),(exp_pos _).le,fun t ht y => ?_⟩
  have he : |frequency H a t| *2 ≤ l := by
    rw [frequency,abs_mul,abs_of_pos (exp_pos _)]
    unfold l
    linarith only [mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 H.hk.le)) (abs_nonneg a)]
  have hs : (frequency H a t*y-frequency H a t^2/(4*H.κ)) +
      (frequency H a t*y-frequency H a t^2/(4*H.κ)) ≤ |l*y| := by
    have := H.hk
    have ha := le_abs_self (frequency H a t*y)
    rw [abs_mul] at ha
    rw [abs_mul,abs_of_pos hl]
    linarith only [ha,mul_le_mul_of_nonneg_right he (abs_nonneg y),
      div_nonneg (sq_nonneg (frequency H a t)) (show 0 ≤ 4*H.κ by positivity)]
  change mode H a (t,y)^2 ≤ exp (c*H.T)*(exp (-c*t)*U l y)
  rw [mode,sq,← exp_add,← mul_assoc,← exp_add]
  exact ((exp_le_exp.mpr hs).trans (controls l y)).trans
    (le_mul_of_one_le_left (zero_le_one.trans (lower l y))
      (Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left ht.2 hc.le])))

theorem shift {C v x : ℝ} (hc : 0 ≤ C) (hv : 0 ≤ v) (hx : x^2 ≤ C*v) (b : ℝ) :
    v/2 ≤ v + b*x + b^2*C/2 := by
  have h : (b*x)^2 ≤ (b^2*C)*v := by
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have hu : 0 ≤ v + b^2*C := add_nonneg hv (mul_nonneg (sq_nonneg _) hc)
  by_contra! hh
  nlinarith only [h,sq_nonneg (v-b^2*C),mul_pos (show 0 < -(2*(b*x))-(v+b^2*C) by linarith)
    (show 0 < -(2*(b*x))+(v+b^2*C) by linarith)]


variable {C : ℝ} (G : Barrier H)

def perturb (hc : 0 ≤ C) (hg : ∀ t ∈ Icc 0 H.T, ∀ y, mode H a (t,y)^2 ≤ C*G.u (t,y))
    (b : ℝ) : Barrier H where
  u z := G.u z + b*mode H a z + b^2*C/2
  ut z := G.ut z + b*modeT H a z
  uy z := G.uy z + b*modeY H a z
  uyy z := G.uyy z + b*modeYY H a z
  cu := by have := G.cu; unfold mode frequency; fun_prop
  ct := by have := G.ct; unfold modeT mode frequency; fun_prop
  cy := by have := G.cy; unfold modeY mode frequency; fun_prop
  ce := by have := G.ce; unfold modeYY mode frequency; fun_prop
  dt := fun t y => ((G.dt t y).add ((mode_dt H a t y).const_mul b)).add_const _
  dy := fun t y => ((G.dy t y).add ((mode_dy H a t y).const_mul b)).add_const _
  dyy := fun t y => (G.dyy t y).add ((mode_dyy H a t y).const_mul b)
  nonneg := fun t ht y => (div_nonneg (G.nonneg t ht y) zero_le_two).trans
    (shift hc (G.nonneg t ht y) (hg t ht y) b)
  proper := by
    intro M
    obtain ⟨K,hk,hK⟩ := G.proper (2*M)
    refine ⟨K,hk,fun t ht y hy => hK t ht y ?_⟩
    linarith only [hy,shift hc (G.nonneg t ht y) (hg t ht y) b]
  rate := by
    intro t ht y
    linarith only [G.rate t ht y,congrArg (fun r : ℝ => b*r) (mode_rate H a t y)]

end Bergomi


end
end LSV.Calibration.V5
