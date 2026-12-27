/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.BergomiSuper

/-!
# Exponential solutions of the backward equation and a proper dominating potential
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


variable (H)

def frequency (a t : ℝ) := a*exp (H.κ*t)
def mode (a : ℝ) (w : ℝ × ℝ) :=
  exp (frequency H a w.1*w.2 - frequency H a w.1^2/(4*H.κ))
def modeT (a : ℝ) (w : ℝ × ℝ) :=
  mode H a w * (H.κ*frequency H a w.1*w.2 - frequency H a w.1^2/2)
def modeY (a : ℝ) (w : ℝ × ℝ) := mode H a w*frequency H a w.1
def modeYY (a : ℝ) (w : ℝ × ℝ) := mode H a w*frequency H a w.1^2

theorem frequency_d (a t : ℝ) :
    HasDerivAt (frequency H a) (H.κ*frequency H a t) t := by
  convert (((hasDerivAt_id' t).const_mul H.κ).exp.const_mul a) using 1
  · rfl
  unfold frequency
  ring

theorem mode_dt (a t y : ℝ) :
    HasDerivAt (fun s => mode H a (s,y)) (modeT H a (t,y)) t := by
  have hd := frequency_d H a t
  convert ((hd.mul_const y).sub ((hd.pow 2).div_const (4*H.κ))).exp using 1
  · rfl
  have := H.hk
  simp only [modeT,mode,Pi.sub_apply,Pi.pow_apply]
  field_simp
  ring

theorem mode_dy (a t y : ℝ) :
    HasDerivAt (fun z => mode H a (t,z)) (modeY H a (t,y)) y := by
  convert (((hasDerivAt_id' y).const_mul (frequency H a t)).sub_const
    (frequency H a t^2/(4*H.κ))).exp using 1
  · rfl
  simp only [modeY,mode,mul_one]

theorem mode_dyy (a t y : ℝ) :
    HasDerivAt (fun z => modeY H a (t,z)) (modeYY H a (t,y)) y := by
  convert (mode_dy H a t y).mul_const (frequency H a t) using 1
  · rfl
  unfold modeY modeYY
  ring

theorem mode_rate (a t y : ℝ) :
    modeT H a (t,y) + (-H.κ*y)*modeY H a (t,y) + modeYY H a (t,y)/2 = 0 := by
  simp only [modeT,modeY,modeYY]
  ring

def background (hl : 0 < l) : Barrier H where
  u := (potential H hl).discounted
  ut := (potential H hl).discountedT
  uy := (potential H hl).discountedY
  uyy := (potential H hl).discountedYY
  cu := by unfold Potential.discounted; simp only [potential,U]; fun_prop
  ct := by unfold Potential.discountedT; simp only [potential,U]; fun_prop
  cy := by unfold Potential.discountedY; simp only [potential,Uy]; fun_prop
  ce := by unfold Potential.discountedYY; simp only [potential,Uyy]; fun_prop
  dt := by
    intro t y
    convert (((hasDerivAt_id' t).const_mul (-(1+l^2/2))).exp.mul_const (U l y)) using 1
    · rfl
    simp only [Potential.discountedT,potential]
    ring
  dy := fun t y => ((potential H hl).dy 0 (left_mem_Icc.mpr H.pos.le) y (mem_univ y)).const_mul
    (exp (-(1+l^2/2)*t))
  dyy := fun t y => ((potential H hl).dyy 0 (left_mem_Icc.mpr H.pos.le) y (mem_univ y)).const_mul
    (exp (-(1+l^2/2)*t))
  nonneg := fun t ht y => ((potential H hl).discounted_pos ht (mem_univ y)).le
  proper := by
    intro M
    let P := potential H hl
    obtain ⟨K,hk,_,hK⟩ := P.proper (exp (P.C*H.T)*M)
    refine ⟨K,hk,fun t ht y hy => hK t ht y (mem_univ y) ?_⟩
    have hm := (P.discounted_pos ht (mem_univ y)).le.trans hy
    change P.discounted (t,y) ≤ M at hy
    rw [Potential.discounted,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 P.C_pos.le)) hm)
  rate := by
    intro t ht y
    let P := potential H hl
    have hu := P.drift t ht 0 y (mem_univ y)
    have hv := (P.lower t ht y (mem_univ y)).trans (P.upper t ht y (mem_univ y))
    change P.Ut (t,y)+ -H.κ*y*P.Uy (t,y)+(1:ℝ)^2/2*P.Uyy (t,y)+P.R (t,y) ≤ _ at hu
    change P.discountedT (t,y)+ -H.κ*y*P.discountedY (t,y)+P.discountedYY (t,y)/2 ≤ 0
    simp only [Potential.discountedT,Potential.discountedY,Potential.discountedYY]
    have hn : P.Ut (t,y) - P.C*P.U (t,y) + -H.κ*y*P.Uy (t,y) + P.Uyy (t,y)/2 ≤ 0 := by
      linarith
    linarith only [mul_nonpos_of_nonneg_of_nonpos (exp_pos (-P.C*t)).le hn]

end Bergomi


end
end LSV.Calibration.V5
