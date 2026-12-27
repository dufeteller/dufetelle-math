/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Quantitative increments from the strong derivative of a translation orbit. -/

open Set

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The strong derivative at zero of a vector's translation orbit
determines its derivative at every other point. -/
theorem hasDerivAt_translationOrbit (P : ℝ → X →L[ℝ] X)
    (hAdd : ∀ s t, P (s+t) = (P s).comp (P t)) (u v : X)
    (h : HasDerivAt (fun t => P t u) v 0) (x : ℝ) :
    HasDerivAt (fun t => P t u) (P x v) x := by
  have hz : HasDerivAt (fun t => P t u) v (x-x) := by
    rw [sub_self]
    exact h
  have hx : HasDerivAt (fun t : ℝ => t-x) 1 x := (hasDerivAt_id x).sub_const x
  have h₀ : HasDerivAt (fun t => P (t-x) u) v x := by
    simpa only [Function.comp_def,one_smul] using HasDerivAt.scomp (h := fun t : ℝ => t-x) x hz hx
  have h₁ := (P x).hasFDerivAt.comp_hasDerivAt x h₀
  have e : (fun t => P x (P (t-x) u)) = fun t => P t u := by
    funext t
    change ((P x).comp (P (t-x))) u = _
    rw [← hAdd,show x+(t-x) = t by ring]
  change HasDerivAt (fun t => P x (P (t-x) u)) (P x v) x at h₁
  rwa [e] at h₁

/-- An operator-norm exponential translation bound turns the strong
generator into a first-order norm bound on translated values. -/
theorem norm_translationOrbit_sub_le (P : ℝ → X →L[ℝ] X)
    (hZero : P 0 = ContinuousLinearMap.id ℝ X)
    (hAdd : ∀ s t, P (s+t) = (P s).comp (P t)) {α : ℝ} (hα : 0 ≤ α)
    (hNorm : ∀ t, ‖P t‖ ≤ Real.exp (α*|t|)) (u v : X)
    (hu : HasDerivAt (fun t => P t u) v 0) (h : ℝ) :
    ‖P h u-u‖ ≤ (Real.exp (α*|h|)*‖v‖)*|h| := by
  let F (t : ℝ) := P t u
  have hF (t : ℝ) : HasDerivAt F (P t v) t := hasDerivAt_translationOrbit P hAdd u v hu t
  have hAbs (t : ℝ) (ht : t ∈ uIcc 0 h) : |t| ≤ |h| := by
    rcases le_total 0 h with hh | hh
    · rw [uIcc_of_le hh] at ht
      rw [abs_of_nonneg ht.1,abs_of_nonneg hh]
      exact ht.2
    · rw [uIcc_of_ge hh] at ht
      rw [abs_of_nonpos ht.2,abs_of_nonpos hh,neg_le_neg_iff]
      exact ht.1
  have b (t : ℝ) (ht : t ∈ uIcc 0 h) : ‖deriv F t‖ ≤ Real.exp (α*|h|)*‖v‖ := by
    rw [(hF t).deriv]
    exact ((P t).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((hNorm t).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hAbs t ht) hα))) (norm_nonneg _))
  have he := (convex_Icc (min 0 h) (max 0 h)).norm_image_sub_le_of_norm_deriv_le
    (f := F) (fun t _ => (hF t).differentiableAt) b left_mem_uIcc right_mem_uIcc
  simpa only [F, hZero, ContinuousLinearMap.id_apply, sub_zero, Real.norm_eq_abs] using he

end DufetelleMath.Analysis
