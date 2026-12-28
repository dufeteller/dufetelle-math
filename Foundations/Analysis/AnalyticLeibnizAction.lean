/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.Ring

/-! Analyticity and operator bounds for a two-term Leibniz action. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {D Z X Y : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A Leibniz action on two affine state responses remains analytic after
substitution of three analytic arguments at the same point. -/
theorem analyticLeibnizAction_comp
    (L₀ L₁ : Z →L[ℝ] Y) (F₀ F₁ : Z →L[ℝ] X →L[ℝ] Y) (A B : D →L[ℝ] Y →L[ℝ] Y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : E → D} {z : E → Z} {x : E → X} {p : E}
    (hd : AnalyticAt ℝ d p) (hz : AnalyticAt ℝ z p) (hx : AnalyticAt ℝ x p) :
    AnalyticAt ℝ (fun v =>
      A (d v) (L₀ (z v) + F₀ (z v) (x v)) + B (d v) (L₁ (z v) + F₁ (z v) (x v))) p := by
  have term (L : Z →L[ℝ] Y) (F : Z →L[ℝ] X →L[ℝ] Y) (M : D →L[ℝ] Y →L[ℝ] Y) :
      AnalyticAt ℝ (fun v => M (d v) (L (z v) + F (z v) (x v))) p := by
    have hg : AnalyticAt ℝ (fun v => L (z v) + F (z v) (x v)) p :=
      ((L.analyticAt (z p)).comp hz).add ((F.analyticAt_bilinear (z p,x p)).comp₂ hz hx)
    exact (M.analyticAt_bilinear (d p,L (z p) + F (z p) (x p))).comp₂ hd hg
  exact (term L₀ F₀ A).add (term L₁ F₁ B)

private theorem norm_leibnizTerm_le
    (L : Z →L[ℝ] Y) (F : Z →L[ℝ] X →L[ℝ] Y) (M : D →L[ℝ] Y →L[ℝ] Y)
    {k l C : ℝ} (hL : ‖L‖ ≤ k) (hF : ‖F‖ ≤ l) (hM : ‖M‖ ≤ C) (d : D) (z : Z) (x : X) :
    ‖M d (L z + F z x)‖ ≤ C*‖d‖ * (k*‖z‖ + l*‖z‖*‖x‖) := by
  refine ((M d).le_of_opNorm_le (M.le_of_opNorm_le hM d) _).trans ?_
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (L.le_of_opNorm_le hL z) ((F z).le_of_opNorm_le (F.le_of_opNorm_le hF z) x)))
    (mul_nonneg ((norm_nonneg M).trans hM) (norm_nonneg d))

/-- The two contributions use the same multiplier bound. Their sum vanishes at
the zero multiplier, with no completeness assumptions on the normed spaces. -/
theorem analyticLeibnizAction
    (L₀ L₁ : Z →L[ℝ] Y) (F₀ F₁ : Z →L[ℝ] X →L[ℝ] Y) (A B : D →L[ℝ] Y →L[ℝ] Y)
    {k₀ k₁ l₀ l₁ C : ℝ}
    (hL₀ : ‖L₀‖ ≤ k₀) (hL₁ : ‖L₁‖ ≤ k₁) (hF₀ : ‖F₀‖ ≤ l₀) (hF₁ : ‖F₁‖ ≤ l₁)
    (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) :
    let S (d : D) (z : Z) (x : X) := A d (L₀ z + F₀ z x) + B d (L₁ z + F₁ z x)
    (∀ p, AnalyticAt ℝ (fun v : D × Z × X => S v.1 v.2.1 v.2.2) p) ∧
    (∀ d z x, ‖S d z x‖ ≤ C*‖d‖*‖z‖*((k₀+k₁)+(l₀+l₁)*‖x‖)) ∧
    ∀ z x, S 0 z x = 0 := by
  intro S
  refine ⟨fun p => ?_,fun d z x => ?_,fun z x => ?_⟩
  · have hz : AnalyticAt ℝ (fun v : D × Z × X => v.2.1) p :=
      analyticAt_fst.comp analyticAt_snd
    have hx : AnalyticAt ℝ (fun v : D × Z × X => v.2.2) p :=
      analyticAt_snd.comp analyticAt_snd
    exact analyticLeibnizAction_comp L₀ L₁ F₀ F₁ A B analyticAt_fst hz hx
  · exact (norm_add_le _ _).trans ((add_le_add
      (norm_leibnizTerm_le L₀ F₀ A hL₀ hF₀ hA d z x)
      (norm_leibnizTerm_le L₁ F₁ B hL₁ hF₁ hB d z x)).trans_eq (by ring))
  · simp [S]

end DufetelleMath.Analysis
