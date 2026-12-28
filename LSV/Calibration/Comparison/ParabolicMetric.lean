/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

import Mathlib.Analysis.InnerProductSpace.Basic

/-! # A parabolic metric without differentiation of the weight

See docs/PARABOLIC_METRIC.md for the heat operator realization and
the analytic argument for small commutators.
-/

open scoped RealInnerProductSpace
set_option autoImplicit false
namespace LSV.Calibration.Comparison.ParabolicMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Difference of two weighted squares as a commutator. -/
theorem identity (T W : E →L[ℝ] E) (A B : E)
    (ht : ∀ x y, ⟪T x,T y⟫ = ⟪x,y⟫)
    (hw : ∀ x y, ⟪W x,y⟫ = ⟪x,W y⟫)
    (he : T (A-B) = A+B) :
    4*⟪W A,B⟫ = ⟪W (T (A-B))-T (W (A-B)),T (A-B)⟫ := by
  rw [inner_sub_left,ht,he,map_add,map_sub]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  rw [hw B A,real_inner_comm (W A) B]
  ring

/-- The equation identifies the norm of the incoming vector with
the sum of the two squared norms. -/
theorem norm_identity (T : E →L[ℝ] E) (A B : E)
    (ht : ∀ x y, ⟪T x,T y⟫ = ⟪x,y⟫)
    (he : T (A-B) = A+B) :
    ‖A-B‖^2 = ‖A‖^2+‖B‖^2 := by
  have h := ht (A-B) (A-B)
  rw [he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    norm_add_sq_real,norm_sub_sq_real] at h
  rw [norm_sub_sq_real]
  linarith

/-- A principal lower bound in the rough metric forces both fields
to vanish once the commutator is sufficiently small. -/
theorem zero_pair (T W : E →L[ℝ] E) (A B : E)
    (ht : ∀ x y, ⟪T x,T y⟫ = ⟪x,y⟫)
    (hw : ∀ x y, ⟪W x,y⟫ = ⟪x,W y⟫)
    (he : T (A-B) = A+B)
    {c δ : ℝ} (hc : δ < 4*c)
    (hp : c*(‖A‖^2+‖B‖^2) ≤ ⟪W A,B⟫)
    (hm : ∀ x, ‖W (T x)-T (W x)‖ ≤ δ*‖x‖) :
    A = 0 ∧ B = 0 := by
  have hs : ‖T (A-B)‖ = ‖A-B‖ := by
    have h := ht (A-B) (A-B)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (T (A-B)),norm_nonneg (A-B)]
  have hu : 4*⟪W A,B⟫ ≤ δ*‖A-B‖^2 := by
    rw [identity T W A B ht hw he, sq, ← mul_assoc]
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (by rw [hs]; exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _))
  rw [norm_identity T A B ht he] at hu
  have hz : ‖A‖^2+‖B‖^2 = 0 := by
    by_contra hn
    have h : 0 < ‖A‖^2+‖B‖^2 := lt_of_le_of_ne (by positivity) (Ne.symm hn)
    linarith [mul_lt_mul_of_pos_right hc h]
  exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖B‖]),
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A‖])⟩

end LSV.Calibration.Comparison.ParabolicMetric
