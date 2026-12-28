/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A rank-one correction to the log-variance pairing

The two Volterra primitives are pinned at opposite outer endpoints.
After solving the two scalar equations with a free endpoint at the
threshold, the constants multiplying the cosine modes satisfy a two
by two system. This module checks the algebraic reduction and the
exclusion of a nonzero solution. See docs/RANK_ONE.md for the analytic
derivation of the system, which is not an assumption-free PDE theorem.
-/

open Real MeasureTheory
set_option autoImplicit false
namespace LSV.Calibration.Comparison.RankOne
noncomputable section

/-- The subtracted mean square leaves a positive reserve. -/
theorem mean_reserve {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 ≤ p) {f : Ω → ℝ}
    (hi : Integrable f μ) (hs : Integrable (fun x => f x ^ 2) μ) :
    (1-p) * (∫ x, f x ^ 2 ∂μ) ≤
      (∫ x, f x ^ 2 ∂μ) - p * (∫ x, f x ∂μ)^2 := by
  let m := ∫ x, f x ∂μ
  have h : (∫ x, 2*m*f x ∂μ) ≤ ∫ x, f x ^ 2 + m^2 ∂μ :=
    integral_mono (hi.const_mul _) (hs.add (integrable_const _))
      (fun x => by nlinarith [sq_nonneg (f x - m)])
  rw [integral_const_mul, integral_add hs (integrable_const _), integral_const] at h
  simp only [probReal_univ, one_smul] at h
  have hh : m^2 ≤ ∫ x, f x ^ 2 ∂μ := by unfold m at *; linarith
  unfold m at hh
  linarith [mul_le_mul_of_nonneg_left hh hp]

/-- A and B are half lengths, u is p divided by T(1-p). -/
def det (A B u : ℝ) :=
  (cos A + 2*u*sin A)*(cos B + 2*u*sin B) -
    (2*u*cosh (A+B)*sin B)*(2*u*cosh (A+B)*sin A)

theorem det_eq (A B u : ℝ) :
    det A B u = cos (A+B) + 2*u*sin (A+B) +
      (1-(2*u*sinh (A+B))^2)*sin A*sin B := by
  unfold det
  rw [Real.cos_add, Real.sin_add]
  linear_combination -4*u^2*sin A*sin B * (Real.cosh_sq_sub_sinh_sq (A+B))

theorem det_positive {A B u : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : A+B ≤ π) (hc : (2*u*sinh (A+B))^2 ≤ 1)
    (hr : 0 < cos (A+B) + 2*u*sin (A+B)) :
    0 < det A B u := by
  rw [det_eq]
  exact add_pos_of_pos_of_nonneg hr (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc)
    (sin_nonneg_of_nonneg_of_le_pi hA (by linarith)))
    (sin_nonneg_of_nonneg_of_le_pi hB (by linarith)))

theorem no_kernel {A B u x y : ℝ} (hd : 0 < det A B u)
    (hl : (cos A + 2*u*sin A)*x + (2*u*cosh (A+B)*sin B)*y = 0)
    (hr : (2*u*cosh (A+B)*sin A)*x + (cos B + 2*u*sin B)*y = 0) :
    x = 0 ∧ y = 0 := by
  have hx : det A B u * x = 0 := by
    unfold det
    linear_combination (cos B + 2*u*sin B) * hl - (2*u*cosh (A+B)*sin B) * hr
  have hy : det A B u * y = 0 := by
    unfold det
    linear_combination (cos A + 2*u*sin A) * hr - (2*u*cosh (A+B)*sin A) * hl
  exact ⟨(mul_eq_zero.mp hx).resolve_left hd.ne', (mul_eq_zero.mp hy).resolve_left hd.ne'⟩

/-- Eliminate both means. The moment identities integrate the free
cosine modes and the particular solutions on the two subintervals. -/
theorem means_and_modes_vanish {A B u p x y D J : ℝ} (hp : p < 1)
    (hd : 0 < det A B u)
    (hD : (1-p)*D = x*sin A + exp (-(A+B))*y*sin B)
    (hJ : (1-p)*J = -x*sin A - exp (A+B)*y*sin B)
    (hx : x*cos A = u*(1-p)*(J-D))
    (hy : y*cos B = u*(1-p)*(exp (-(A+B))*J-exp (A+B)*D)) :
    x = 0 ∧ y = 0 ∧ D = 0 ∧ J = 0 := by
  have he : exp (A+B)*exp (-(A+B)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hl : (cos A + 2*u*sin A)*x + (2*u*cosh (A+B)*sin B)*y = 0 := by
    rw [cosh_eq]
    linear_combination hx + u*hJ - u*hD
  have hr : (2*u*cosh (A+B)*sin A)*x + (cos B + 2*u*sin B)*y = 0 := by
    rw [cosh_eq]
    linear_combination hy + u*exp (-(A+B))*hJ - u*exp (A+B)*hD - 2*u*y*sin B*he
  obtain ⟨rx,ry⟩ := no_kernel hd hl hr
  have hn := (sub_pos.mpr hp).ne'
  simp only [rx,ry,neg_zero,zero_mul,mul_zero,add_zero,sub_zero] at hD hJ
  exact ⟨rx,ry,(mul_eq_zero.mp hD).resolve_left hn,(mul_eq_zero.mp hJ).resolve_left hn⟩

/-- At the maximal length this choice of u cancels every dependence
of the determinant on the position of the threshold. -/
theorem tuned_det {A B : ℝ} (ht : 0 < A+B) :
    det A B (1 / (2*sinh (A+B))) =
      (sin (A+B) + sinh (A+B)*cos (A+B)) / sinh (A+B) := by
  have hs : 0 < sinh (A+B) := by
    rw [sinh_eq]
    exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by norm_num)
  rw [det_eq, show 2*(1 / (2*sinh (A+B)))*sinh (A+B) = 1 by field_simp]
  simp only [one_pow, sub_self, zero_mul, add_zero]
  field_simp
  ring


/-- A common correction for every section of half-length at most Z. -/
theorem uniform_det {A B Z : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : 0 < A+B) (hz : A+B ≤ Z) (ht : Z ≤ π)
    (hroot : 0 < sin Z + sinh Z*cos Z) :
    0 < det A B (Z / (2*(A+B)*sinh Z)) := by
  have hp := hx.trans_le hz
  have hs := sinh_pos_iff.mpr hp
  have cv : ConvexOn ℝ (Set.Ici 0) sinh := by
    refine convexOn_of_deriv2_nonneg (convex_Ici _) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn ?_ ?_
    · rw [Real.deriv_sinh]
      exact differentiable_cosh.differentiableOn
    · intro t h
      rw [Function.iterate_succ_apply', Function.iterate_one, Real.deriv_sinh, Real.deriv_cosh]
      exact sinh_nonneg_iff.mpr (interior_subset h)
  let r := (A+B)/Z
  have hr : 0 ≤ r := div_nonneg hx.le hp.le
  have hq : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hp).mpr hz)
  have he : r+(1-r) = 1 := by ring
  have h1 := cv.2 (Set.mem_Ici.mpr hp.le) (Set.mem_Ici.mpr le_rfl) hr hq he
  have h2 := strictConcaveOn_sin_Icc.concaveOn.2 ⟨hp.le,ht⟩ ⟨le_rfl,pi_pos.le⟩ hr hq he
  simp only [smul_eq_mul, mul_zero, add_zero, sinh_zero, sin_zero,
    show r*Z = A+B from div_mul_cancel₀ _ hp.ne'] at h1 h2
  apply det_positive ha hb (hz.trans ht)
  · have hl : 2*(Z / (2*(A+B)*sinh Z))*sinh (A+B) ≤ 1 := by
      unfold r at h1
      field_simp at h1 ⊢
      linarith
    have hn := sinh_pos_iff.mpr hx
    have hh : 0 ≤ 2*(Z / (2*(A+B)*sinh Z))*sinh (A+B) := by positivity
    nlinarith
  · have hl : sin Z / sinh Z ≤ 2*(Z / (2*(A+B)*sinh Z))*sin (A+B) := by
      unfold r at h2
      field_simp at h2 ⊢
      linarith
    have he' : -cos Z < sin Z / sinh Z := (lt_div_iff₀ hs).mpr (by linarith)
    linarith [cos_le_cos_of_nonneg_of_le_pi hx.le ht hz]


/-- With one fixed mean penalty, the section system has only the zero solution. -/
theorem uniform_vanishing {A B Z p x y D J : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : 0 < A+B) (hz : A+B ≤ Z) (ht : Z ≤ π)
    (hroot : 0 < sin Z + sinh Z*cos Z) (hp : p = Z/(Z+sinh Z))
    (hD : (1-p)*D = x*sin A + exp (-(A+B))*y*sin B)
    (hJ : (1-p)*J = -x*sin A - exp (A+B)*y*sin B)
    (hl : x*cos A = p/(2*(A+B))*(J-D))
    (hr : y*cos B = p/(2*(A+B))*(exp (-(A+B))*J-exp (A+B)*D)) :
    0 < p ∧ p < 1 ∧ x = 0 ∧ y = 0 ∧ D = 0 ∧ J = 0 := by
  have h := hx.trans_le hz
  have hs := sinh_pos_iff.mpr h
  have h₁ : p < 1 := hp ▸ (div_lt_one (add_pos h hs)).mpr (by linarith)
  have he : Z/(2*(A+B)*sinh Z)*(1-p) = p/(2*(A+B)) := by
    rw [hp]
    field_simp
    ring
  refine ⟨hp.symm ▸ div_pos h (add_pos h hs), h₁,
    means_and_modes_vanish h₁ (uniform_det ha hb hx hz ht hroot) hD hJ ?_ ?_⟩
  · rwa [he]
  · rwa [he]

end
end LSV.Calibration.Comparison.RankOne
