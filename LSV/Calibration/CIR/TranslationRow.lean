/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TranslationPrice

/-!
# A common row bound for price and factor translations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

variable {v : ℝ × ℝ} {r s d t x u B : ℝ} {S : Strip D}


def rowDistance (v : ℝ × ℝ) (t x : ℝ) :=
  ∫ y, |U.planeRow (t,x+v.1) (y+v.2)-U.planeRow (t,x) y|

def Admissible (r s : ℝ) (v : ℝ × ℝ) :=
  (v.2 = 0 ∧ v.1 ∈ Icc 0 1 ∧ v.1 ≤ s^2 ∧ v.1 ≤ incrementScale r s) ∨
    (v.1 = 0 ∧ v.2 ∈ Icc 0 (r*s))

theorem Admissible.step (h : Admissible r s v) : v.1 ∈ Icc 0 1 := by
  rcases h with h|h
  · exact h.2.1
  simp [h.1]

def rowBound (S : Strip D) (B r s : ℝ) (v : ℝ × ℝ) (t x : ℝ) :=
  3*B*(U.translationWeight r s (t,x)+U.translationWeight r s (t,x+v.1)+U.lineWeight S r s t)

theorem weight_ge (hz : U.h.Fibre z) (r : ℝ) (hs : 0 < s) : s ≤ U.translationWeight r s z := by
  have hx : 0 ≤ U.X z := U.energy.row_positive _ _
  refine le_trans ?_ (U.translationWeight_lower r hs z)
  refine le_add_of_nonneg_of_le (U.smallMass_bounds r hz).1 (le_mul_of_one_le_right hs.le ?_)
  nlinarith [reg.nonnegative (show 0 ≤ U.M z from (Physical.mean_pos _ _).le)]

theorem row_bound (hl : U.OnLine S t) (hr : 0 < r) (hs : 0 < s) (hB : 0 < B)
    (hb : ∀ y ∈ Icc (-S.K) S.K, U.F.q.q (t,y) ≤ B)
    (hi : Integrable (fun x => U.translationWeight r s (t,x)) S.space)
    (hd : Admissible r s v)
    (hx : x ∈ Icc (-S.K) S.K) (hu : x+v.1 ∈ Icc (-S.K) S.K)
    (ax : U.h.AtPrice (U.energy.G .price) (t,x))
    (au : U.h.AtPrice (U.energy.G .price) (t,x+v.1))
    (hv : (∫ y, |U.planeRow (t,x) (y+v.2)-U.planeRow (t,x) y|) ≤
      2*U.F.q.q (t,x)*U.translationWeight r s (t,x)) :
    U.rowDistance v t x ≤ U.rowBound S B r s v t x := by
  have h₁ := U.weight_ge ax.fibre r hs
  have h₂ := U.weight_ge au.fibre r hs
  have h₃ := U.lineWeight_bound hl r hs hi
  have h₄ := mul_nonneg hs.le (U.lineCost_pos S t)
  unfold rowDistance rowBound
  rcases hd with ⟨he,h,h',hg⟩|⟨he,_⟩
  · have hh := U.price_increment hl hs hB hb hx hu (le_add_of_nonneg_right h.1)
      (by simpa only [add_sub_cancel_left] using h')
    have hj := U.line_gap hl hr hs hx hu ax au (by
      rwa [abs_sub_comm,add_sub_cancel_left,abs_of_nonneg h.1])
    simp only [he,add_zero]
    refine (U.row_comparison ax.fibre au.fibre (hb _ hx)).trans
      ((add_le_add hh (mul_le_mul_of_nonneg_left hj hB.le)).trans ?_)
    rw [← mul_add,mul_comm 3 B,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hB.le
  simp only [he,add_zero] at *
  refine hv.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _ hx)
    (by norm_num : (0:ℝ) ≤ 2)) (hs.le.trans h₁)).trans ?_)
  rw [mul_comm 2 B,mul_comm 3 B,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hB.le
end Quadratic.Construction
end
end LSV.Calibration.CIR
