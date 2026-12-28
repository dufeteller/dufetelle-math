/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TailCompensatedEvolutionInverse

/-! Extension of an energy bound on a kernel by a quadratic penalty.
The observation and section can vary with the date. -/

open InnerProductSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.Analysis

noncomputable def kernelPenalty (κ β K δ : ℝ) :=
  (κ + 2*β + K + 4*K^2/κ)/δ^2

theorem kernelPenalty_nonneg {κ β K δ : ℝ} (hk : 0 < κ) (hb : 0 ≤ β) (hK : 0 ≤ K) :
    0 ≤ kernelPenalty κ β K δ := by
  unfold kernelPenalty
  positivity

private theorem penalty_step {κ β K δ x y z p q w a b : ℝ}
    (hk : 0 < κ) (hb : 0 ≤ β) (hK : 0 ≤ K) (hd : 0 < δ)
    (hx : x^2 ≤ 2*y^2 + 2*z^2) (hz : δ*z ≤ w) (hz₀ : 0 ≤ z)
    (hp : q^2 ≤ 2*p^2 + 2*z^2)
    (hy : κ*y^2 ≤ b + β*q^2) (ha : b ≤ a + 2*K*x*z + K*z^2) :
    κ/4*x^2 ≤ a + kernelPenalty κ β K δ * w^2 + 2*β*p^2 := by
  have he : 2*K*x*z ≤ κ/4*x^2 + 4*K^2/κ*z^2 := by
    field_simp
    nlinarith only [sq_nonneg (κ*x-4*K*z)]
  have he' : (κ+2*β+K+4*K^2/κ)*z^2 ≤ kernelPenalty κ β K δ * w^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hd.le hz₀) hz 2) (kernelPenalty_nonneg hk hb hK))
    unfold kernelPenalty
    rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hx hk.le,mul_le_mul_of_nonneg_left hp hb,he,he',hy,ha]

variable {V H W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem sq_transfer {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u‖^2 ≤ 2*‖u-v‖^2 + 2*‖v‖^2 := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg u) (norm_le_norm_sub_add u v) 2,
    sq_nonneg (‖u-v‖-‖v‖)]

private theorem diagonal_upper (A : V →L[ℝ] V →L[ℝ] ℝ) {K : ℝ} (ha : ‖A‖ ≤ K)
    (u z : V) :
    A (u-z) (u-z) ≤ A u u + 2*K*‖u‖*‖z‖ + K*‖z‖^2 := by
  have h (x y : V) : |A x y| ≤ K*‖x‖*‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact ((A x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (A.le_of_opNorm_le ha x) (norm_nonneg y))
  rw [map_sub A,sub_apply,map_sub,map_sub]
  linarith only [(abs_le.mp (h u z)).1,(abs_le.mp (h z u)).1,(abs_le.mp (h z z)).2]

/-- The extension is unchanged on the kernel. A scaled section with
a uniform positive lower bound suffices, even if it is not orthogonal. -/
theorem garding_of_kernel_penalty (A : V →L[ℝ] V →L[ℝ] ℝ)
    (S : V →L[ℝ] H) (P : V →L[ℝ] W) (i : W →L[ℝ] V)
    {κ β K δ m : ℝ} (hk : 0 < κ) (hb : 0 ≤ β) (hd : 0 < δ) (hm : δ ≤ m)
    (ha : ‖A‖ ≤ K) (hs : ‖S‖ ≤ 1) (hi : ∀ w, ‖i w‖ ≤ ‖w‖)
    (hp : ∀ w, P (i w) = m • w)
    (hg : ∀ u, P u = 0 → κ*‖u‖^2 ≤ A u u + β*‖S u‖^2) (u : V) :
    κ/4*‖u‖^2 ≤ (A + kernelPenalty κ β K δ • hilbertPivotMass P) u u + 2*β*‖S u‖^2 := by
  have hm₀ := hd.trans_le hm
  let z := m⁻¹ • i (P u)
  have hz : δ*‖z‖ ≤ ‖P u‖ := by
    refine (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans ?_
    dsimp only [z]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm₀.le),← mul_assoc,
      mul_inv_cancel₀ hm₀.ne',one_mul]
    exact hi _
  have hx : P (u-z) = 0 := by
    dsimp only [z]
    rw [map_sub,map_smul,hp,smul_smul,inv_mul_cancel₀ hm₀.ne',one_smul,sub_self]
  have hq : ‖S (u-z)‖^2 ≤ 2*‖S u‖^2 + 2*‖z‖^2 := by
    have h := S.le_of_opNorm_le hs z
    rw [one_mul] at h
    have h' := sq_transfer (S (u-z)) (-S z)
    rw [map_sub,sub_neg_eq_add,sub_add_cancel,norm_neg] at h'
    rw [map_sub]
    exact h'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h 2) (by norm_num)))
  rw [add_apply,smul_apply,add_apply,smul_apply,smul_eq_mul,hilbertPivotMass_apply,
    real_inner_self_eq_norm_sq]
  exact penalty_step hk hb ((norm_nonneg A).trans ha) hd (sq_transfer u z) hz
    (norm_nonneg _) hq (hg _ hx) (diagonal_upper A ha u z)

end DufetelleMath.Analysis
