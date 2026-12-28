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

/-! # Shifted price resolvent for variable factor variance

The product rule and inverse relation are hypotheses on vectors in the
operator domain. No bounded extension of a derivative is assumed.
See docs/VARIABLE_DIFFUSION.md for the PDE application. -/

open scoped RealInnerProductSpace
set_option autoImplicit false
namespace LSV.Calibration.Comparison.VariableDiffusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Commute multiplication by d through the inverse price derivative.
Here G applies the spatial derivative of the multiplier. -/
theorem commute (R M : E →L[ℝ] E) (D G : E → E) (v : E)
    (hinv : R (D (M v)) = M v)
    (hrule : D (M v) = M (D v) + G v) :
    R (M (D v)) = M v - R (G v) := by
  rw [hrule, map_add] at hinv
  exact eq_sub_of_add_eq hinv

/-- Diffusion loses at most L divided by the shift. -/
theorem shifted_bound (R M : E →L[ℝ] E) (D G : E → E) (v : E)
    (hinv : R (D (M v)) = M v)
    (hrule : D (M v) = M (D v) + G v)
    {a L d : ℝ} (ha : 0 < a) (hr : ‖R‖ ≤ 1/a)
    (hg : ‖G v‖ ≤ L*‖v‖) (hm : d*‖v‖^2 ≤ ⟪M v,v⟫) :
    (d-L/a)*‖v‖^2 ≤ ⟪R (M (D v)),v⟫ := by
  rw [commute R M D G v hinv hrule, inner_sub_left]
  have h : ⟪R (G v),v⟫ ≤ L/a*‖v‖^2 := by
    calc
      _ ≤ ‖R (G v)‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (1/a*(L*‖v‖))*‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (R.le_opNorm _).trans (mul_le_mul hr hg (norm_nonneg _) (by positivity))
      _ = _ := by ring
  linarith

/-- The shift can preserve any strict covariance margin. -/
theorem choose_shift {d δ K L : ℝ} (hd : 0 < d) (hp : 0 < δ)
    (hl : 0 ≤ L) (hk : K^2 < d*δ) :
    ∃ a τ : ℝ, 1 ≤ a ∧ 0 < τ ∧ τ < d-L/a ∧ K^2/τ < δ := by
  let τ := (d+K^2/δ)/2
  have h : K^2/δ < d := (div_lt_iff₀ hp).mpr hk
  have ht : 0 < τ := by unfold τ; positivity
  have he : 0 < d-τ := by unfold τ; linarith
  let a := 1+L/(d-τ)
  have ha : 1 ≤ a := le_add_of_nonneg_right (div_nonneg hl he.le)
  refine ⟨a,τ,ha,ht,?_,(div_lt_iff₀ ht).mpr ?_⟩
  · have hh : L/a < d-τ := by
      rw [div_lt_iff₀ (by linarith : 0 < a), mul_comm, ← div_lt_iff₀ he]
      unfold a
      linarith
    linarith
  · rw [mul_comm, ← div_lt_iff₀ hp]
    unfold τ
    linarith

theorem principal_reserve {d δ K L a τ : ℝ} (ht : 0 < τ)
    (hd : τ < d-L/a) (hk : K^2/τ < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ,
      c*(x^2+y^2) ≤ δ*x^2 + (d-L/a)*y^2 - 2*K*x*y := by
  let c := min (δ-K^2/τ) (d-L/a-τ)
  refine ⟨c, lt_min (sub_pos.mpr hk) (sub_pos.mpr hd), fun x y => ?_⟩
  have h : 2*K*x*y ≤ K^2/τ*x^2 + τ*y^2 := by
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ ht]
    nlinarith only [sq_nonneg (K*x-τ*y)]
  linarith [mul_le_mul_of_nonneg_right (show c ≤ δ-K^2/τ from min_le_left _ _) (sq_nonneg x),
    mul_le_mul_of_nonneg_right (show c ≤ d-L/a-τ from min_le_right _ _) (sq_nonneg y)]

/-- A common shift and a common coercivity constant for all sections,
including all vectors on which the product rule and inverse apply. -/
theorem uniform_reserve {d δ K L : ℝ} (hd : 0 < d) (hp : 0 < δ)
    (hl : 0 ≤ L) (hk : K^2 < d*δ) :
    ∃ a c : ℝ, 1 ≤ a ∧ 0 < c ∧
      ∀ (R M : E →L[ℝ] E) (D G : E → E) (v : E) (x : ℝ),
      R (D (M v)) = M v → D (M v) = M (D v) + G v →
      ‖R‖ ≤ 1/a → ‖G v‖ ≤ L*‖v‖ → d*‖v‖^2 ≤ ⟪M v,v⟫ →
      c*(x^2+‖v‖^2) ≤ δ*x^2 + ⟪R (M (D v)),v⟫ - 2*K*x*‖v‖ := by
  obtain ⟨a,τ,ha,ht,hm,hn⟩ := choose_shift hd hp hl hk
  obtain ⟨c,hc,h⟩ := principal_reserve ht hm hn
  refine ⟨a,c,ha,hc,fun R M D G v x hi hf hr hg he => ?_⟩
  have hb := shifted_bound R M D G v hi hf (by linarith : 0 < a) hr hg he
  linarith [h x ‖v‖]

end LSV.Calibration.Comparison.VariableDiffusion
