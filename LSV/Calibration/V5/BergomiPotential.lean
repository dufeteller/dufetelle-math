/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Bergomi

/-!
# Two-sided exponential Lyapunov function for the Ornstein–Uhlenbeck factor
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries
namespace Bergomi

variable (H : Inputs) {t x y z l : ℝ}


def U (l y : ℝ) := 1 + exp (l*y) + exp (-l*y)
def Uy (l y : ℝ) := l*(exp (l*y) - exp (-l*y))
def Uyy (l y : ℝ) := l^2*(exp (l*y) + exp (-l*y))

theorem lower (l y : ℝ) : 1 ≤ U l y := by unfold U; linarith [exp_pos (l*y),exp_pos (-l*y)]

theorem controls (l y : ℝ) : exp |l*y| ≤ U l y := by
  unfold U
  rcases le_total 0 (l*y) with h|h
  · rw [abs_of_nonneg h]; linarith [exp_pos (-l*y)]
  rw [abs_of_nonpos h,← neg_mul]; linarith [exp_pos (l*y)]

theorem square (l y : ℝ) : l^2/2*y^2 ≤ U l y := by
  have h := pow_div_factorial_le_exp _ (abs_nonneg (l*y)) 2
  rw [sq_abs,mul_pow] at h
  norm_num [Nat.factorial] at h
  rw [← abs_mul] at h
  linarith [controls l y]

theorem inward (hl : 0 < l) (y : ℝ) : 0 ≤ y * Uy l y := by
  unfold Uy
  rcases le_total 0 y with h|h
  · exact mul_nonneg h (mul_nonneg hl.le (sub_nonneg.mpr (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) h))))
  exact mul_nonneg_of_nonpos_of_nonpos h (mul_nonpos_of_nonneg_of_nonpos hl.le
    (sub_nonpos.mpr (exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) h))))

def potential (hl : 0 < l) : Potential (data H) where
  U w := U l w.2
  Ut _ := 0
  Uy w := Uy l w.2
  Uyy w := Uyy l w.2
  R w := U l w.2
  mU := by unfold U; fun_prop
  mt := measurable_const
  my := by unfold Uy; fun_prop
  myy := by unfold Uyy; fun_prop
  mR := by unfold U; fun_prop
  continuous := by
    intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> (try simp only [U, Uy, Uyy]) <;> fun_prop
  dt := fun t _ y _ => (hasDerivAt_const t (U l y)).hasDerivWithinAt
  dy := by
    intro t ht y hy
    convert ((hasDerivAt_const y (1:ℝ)).add
      ((hasDerivAt_id' y).const_mul l).exp).add ((hasDerivAt_id' y).const_mul (-l)).exp using 1
    · rfl
    unfold Uy
    ring
  dyy := by
    intro t ht y hy
    convert ((((hasDerivAt_id' y).const_mul l).exp).sub
      ((hasDerivAt_id' y).const_mul (-l)).exp).const_mul l using 1
    · rfl
    unfold Uyy
    ring
  C := 1+l^2/2
  C_pos := by positivity
  lower := fun _ _ y _ => lower l y
  upper := fun _ _ _ _ => le_rfl
  drift := by
    intro t ht x y hy
    change 0+ -H.κ*y*Uy l y+(1:ℝ)^2/2*Uyy l y+U l y ≤ _
    have := mul_nonneg H.hk.le (inward hl y)
    unfold U Uyy
    linarith [sq_nonneg l]
  proper := by
    intro N
    refine ⟨Icc (-N/l) (N/l),isCompact_Icc,subset_univ _,fun _ _ y _ hy => ?_⟩
    have hu := (exp_le_exp.mpr (le_refl |l*y|)).trans ((controls l y).trans hy)
    have h := add_one_le_exp |l*y|
    rw [abs_mul,abs_of_pos hl] at h hu
    rw [mem_Icc,div_le_iff₀ hl,le_div_iff₀ hl]
    constructor <;> nlinarith [le_abs_self y,neg_le_abs y]
  rate := 1
  rate_pos := one_pos
  G y := exp (-(l^2/2)*y^2)
  integrable := (integrable_exp_neg_mul_sq (by positivity)).integrableOn
  majorant := by
    intro t ht y hy
    exact exp_le_exp.mpr (by linarith [square l y])
  alpha := 1
  alpha_pos := one_pos
  envelope := by
    refine ⟨3+l+l^2,by positivity,fun _ _ y _ => ?_⟩
    rw [abs_zero,one_mul]
    have h := add_one_le_exp (U l y)
    have ha : |Uy l y| ≤ l*U l y := by
      rw [Uy,abs_mul,abs_of_pos hl]
      apply mul_le_mul_of_nonneg_left _ hl.le
      unfold U
      rw [abs_le]
      constructor <;> linarith [exp_pos (l*y),exp_pos (-l*y)]
    have hb : |Uyy l y| ≤ l^2*U l y := by
      rw [Uyy,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by unfold U; linarith) (sq_nonneg _)
    dsimp only
    linarith [sq_nonneg l,lower l y, mul_le_mul_of_nonneg_left h hl.le,
      mul_le_mul_of_nonneg_left h (sq_nonneg l)]

end Bergomi


end
end LSV.Calibration.V5
