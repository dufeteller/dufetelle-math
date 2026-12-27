/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Series
import LSV.Corollaries.Convergence

/-!
# The five components of the Lyapunov series
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

namespace Powers
namespace Series
variable {d : Model} {μ : ProbabilityMeasure (ℝ × ℝ)} {ν t y : ℝ} (S : Series d μ ν)

def coeff (n : ℕ) (t : ℝ) := (S.term n).a * exp (-(S.term n).C*t)
def scale (f : ℕ → ℝ → ℝ) (n : ℕ) (w : ℝ × ℝ) := S.coeff n w.1 * f n w.2

def F := S.scale (fun n => W (q ν n) (p ν n))
def Ft := S.scale (fun n y => (-(S.term n).C)*W (q ν n) (p ν n) y)
def Fy := S.scale (fun n => W₁ (q ν n) (p ν n))
def Fyy := S.scale (fun n => W₂ (q ν n) (p ν n))
def D := S.scale (fun n y => (S.term n).c*loss (p ν n) y)

theorem coeff_pos (n : ℕ) (t : ℝ) : 0 < S.coeff n t := mul_pos (S.term n).posa (exp_pos _)

theorem good (f : ℕ → ℝ → ℝ) (hm : ∀ n, Measurable (f n))
    (hc : ∀ n y, 0 < y → ContinuousAt (f n) y)
    (hb : ∀ n y, |f n y| ≤ total (q ν n) (p ν n) (S.term n).C (S.term n).c y) :
    Good (r ν) (S.scale f) where
  meas := by
    intro n
    exact Measurable.mul (by unfold coeff; fun_prop) ((hm n).comp measurable_snd)
  cont := by
    intro n t y _ hy
    exact ContinuousAt.mul (by unfold coeff; fun_prop)
      ((hc n y hy).comp (g := f n) (f := Prod.snd) continuous_snd.continuousAt)
  bound := by
    intro n t y ht hy
    rw [Real.norm_eq_abs,scale,abs_mul,abs_of_pos (S.coeff_pos n t)]
    exact (mul_le_mul_of_nonneg_left (hb n y) (S.coeff_pos n t).le).trans
      ((S.term n).small t ht y hy)

private theorem component (a b c d e : ℝ) :
    let T := |a|+|b|+|c|+|d|+|e|
    |a| ≤ T ∧ |b| ≤ T ∧ |c| ≤ T ∧ |d| ≤ T ∧ |e| ≤ T := by
  dsimp
  have := abs_nonneg a
  have := abs_nonneg b
  have := abs_nonneg c
  have := abs_nonneg d
  have := abs_nonneg e
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem gF : Good (r ν) S.F :=
  S.good _ (by intro n; unfold W; fun_prop)
    (fun n _ hy => (deriv₁ _ _ hy).continuousAt) (fun _ _ => (component _ _ _ _ _).1)

theorem gFt : Good (r ν) S.Ft :=
  S.good _ (by intro n; unfold W; fun_prop)
    (fun _ _ hy => continuousAt_const.mul (deriv₁ _ _ hy).continuousAt)
    (fun _ _ => (component _ _ _ _ _).2.1)

theorem gFy : Good (r ν) S.Fy :=
  S.good _ (by intro n; unfold W₁; fun_prop)
    (fun _ _ hy => (deriv₂ _ _ hy).continuousAt) (fun _ _ => (component _ _ _ _ _).2.2.1)

theorem gFyy : Good (r ν) S.Fyy :=
  S.good _ (by intro n; unfold W₂; fun_prop)
    (fun _ y hy => (continuousAt_const.mul (Real.continuousAt_rpow_const y _ (Or.inl hy.ne'))).add
      (continuousAt_const.mul (Real.continuousAt_rpow_const y _ (Or.inl hy.ne'))))
    (fun _ _ => (component _ _ _ _ _).2.2.2.1)

theorem gD : Good (r ν) S.D :=
  S.good _ (by intro n; unfold loss; fun_prop)
    (fun _ y hy => continuousAt_const.mul (Real.continuousAt_rpow_const y _ (Or.inl hy.ne')))
    (fun _ _ => (component _ _ _ _ _).2.2.2.2)

def U (w : ℝ × ℝ) := 1 + sumF S.F w
def R (w : ℝ × ℝ) := S.U w + sumF S.D w

theorem dt (ht : -1 < t) (hy : 0 < y) :
    HasDerivAt (fun z => S.U (z,y)) (sumF S.Ft (t,y)) t := by
  apply HasDerivAt.const_add
  refine S.gF.time S.gFt ht hy ?_
  intro n z
  have hd := (((hasDerivAt_id' z).const_mul (-(S.term n).C)).exp.const_mul (S.term n).a).mul_const
    (W (q ν n) (p ν n) y)
  convert hd using 1
  · rfl
  · unfold Ft scale coeff
    ring

theorem dy (ht : -1 < t) (hy : 0 < y) :
    HasDerivAt (fun z => S.U (t,z)) (sumF S.Fy (t,y)) y :=
  (S.gF.space S.gFy ht hy (fun n _ hz => (deriv₁ _ _ hz).const_mul (S.coeff n t))).const_add 1

theorem dyy (ht : -1 < t) (hy : 0 < y) :
    HasDerivAt (fun z => sumF S.Fy (t,z)) (sumF S.Fyy (t,y)) y :=
  S.gFy.space S.gFyy ht hy (fun n _ hz => (deriv₂ _ _ hz).const_mul (S.coeff n t))


end Series

end Powers

end
end LSV.Interval.Corollaries
