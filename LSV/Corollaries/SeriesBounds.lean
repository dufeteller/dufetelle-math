/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Components

/-!
# Dissipation, simultaneous lower estimates and compact containment
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

namespace Powers
namespace Series
variable {d : Model} {μ : ProbabilityMeasure (ℝ × ℝ)} {ν t y : ℝ} (S : Series d μ ν)

def m (n : ℕ) := S.coeff n d.T

theorem mpos (n : ℕ) : 0 < S.m n := S.coeff_pos n d.T

theorem m_le (n : ℕ) (ht : t ∈ Icc 0 d.T) : S.m n ≤ S.coeff n t :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr (S.term n).posC.le))) (S.term n).posa.le

theorem leF (n : ℕ) (ht : t ∈ Icc 0 d.T) (hy : 0 < y) :
    S.m n * W (q ν n) (p ν n) y ≤ sumF S.F (t,y) := by
  apply (mul_le_mul_of_nonneg_right (S.m_le n ht) (zero_le_one.trans (one hy))).trans
  exact (S.gF.summable (by linarith [ht.1] : -1 < t) hy).le_tsum n
    (fun j _ => mul_nonneg (S.coeff_pos j t).le (zero_le_one.trans (one hy)))

theorem leD (n : ℕ) (ht : t ∈ Icc 0 d.T) (hy : 0 < y) :
    S.m n * (S.term n).c * loss (p ν n) y ≤ sumF S.D (t,y) := by
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_right (S.m_le n ht)
    (mul_pos (S.term n).posc (rpow_pos_of_pos hy _)).le).trans
  exact (S.gD.summable (by linarith [ht.1] : -1 < t) hy).le_tsum n
    (fun j _ => (mul_pos (S.coeff_pos j t)
      (mul_pos (S.term j).posc (rpow_pos_of_pos hy _))).le)

theorem upper (ht : t ∈ Icc 0 d.T) (hy : 0 < y) : S.U (t,y) ≤ S.R (t,y) :=
  le_add_of_nonneg_right ((mul_pos (mul_pos (S.mpos 0) (S.term 0).posc)
    (rpow_pos_of_pos hy _)).le.trans (S.leD 0 ht hy))

theorem lower (ht : t ∈ Icc 0 d.T) (hy : 0 < y) :
    1+S.m 0*(y^2 + y^(-p ν 0)) ≤ S.U (t,y) := by
  have ha : y^2 ≤ 1+y^(q ν 0) := by
    rcases le_total y 1 with h|h
    · exact (pow_le_one₀ hy.le h).trans (le_add_of_nonneg_right (rpow_pos_of_pos hy _).le)
    rw [← Real.rpow_two]
    exact (rpow_le_rpow_of_exponent_le h (q_ge S.index 0)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact add_le_add_right ((mul_le_mul_of_nonneg_left
    (add_le_add_left ha _) (S.mpos 0).le).trans (S.leF 0 ht hy)) 1

theorem drift (ht : t ∈ Icc 0 d.T) (x : ℝ) (hy : y ∈ d.I) :
    sumF S.Ft (t,y) + d.b (t,x,y)*sumF S.Fy (t,y) +
      d.eta (t,x,y)^2/2*sumF S.Fyy (t,y) + S.R (t,y) ≤ S.U (t,y) := by
  have hy' : 0 < y := by rwa [S.half] at hy
  have h : -1 < t := by linarith [ht.1]
  let b := d.b (t,x,y)
  let a := d.eta (t,x,y)^2/2
  have ht' := S.gFt.summable h hy'
  have hu := S.gFy.summable h hy'
  have hv := S.gFyy.summable h hy'
  have hw := S.gD.summable h hy'
  have hsum : (∑' n, (S.Ft n (t,y) + b*S.Fy n (t,y) +
      a*S.Fyy n (t,y) + S.D n (t,y))) ≤ 0 := by
    apply tsum_nonpos
    intro n
    have hh := mul_le_mul_of_nonneg_left
      ((S.term n).action (t,x,y) ⟨ht,hy⟩) (S.coeff_pos n t).le
    unfold Ft Fy Fyy D scale b a
    dsimp only at hh ⊢
    linarith only [hh]
  rw [((ht'.add (hu.mul_left b)).add (hv.mul_left a)).tsum_add hw,
    (ht'.add (hu.mul_left b)).tsum_add (hv.mul_left a), ht'.tsum_add (hu.mul_left b),
    hu.tsum_mul_left, hv.tsum_mul_left] at hsum
  unfold R sumF
  unfold b a at hsum
  linarith only [hsum]

end Series

end Powers

end
end LSV.Interval.Corollaries
