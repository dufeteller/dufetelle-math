/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Bounded inversion of the marginal and centered equations after splitting. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X₀ X₁ Y₀ Y₁ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]

/-- First solve the marginal coordinate, then subtract its induced load
before solving the centered equation. -/
noncomputable def triangularEvolutionEquiv
    (B : X₀ ≃L[ℝ] Y₀) (D : X₁ ≃L[ℝ] Y₁) (C : X₀ →L[ℝ] Y₁) :
    (X₀ × X₁) ≃L[ℝ] (Y₀ × Y₁) := by
  let P := ContinuousLinearMap.fst ℝ X₀ X₁
  let Q := ContinuousLinearMap.snd ℝ X₀ X₁
  let P' := ContinuousLinearMap.fst ℝ Y₀ Y₁
  let Q' := ContinuousLinearMap.snd ℝ Y₀ Y₁
  let R := B.symm.toContinuousLinearMap.comp P'
  let A := (B.toContinuousLinearMap.comp P).prod (C.comp P+D.toContinuousLinearMap.comp Q)
  let I := R.prod (D.symm.toContinuousLinearMap.comp (Q'-C.comp R))
  refine ContinuousLinearEquiv.equivOfInverse A I ?_ ?_
  · intro x
    change (B.symm (B x.1),D.symm (C x.1+D x.2-C (B.symm (B x.1)))) = x
    rw [B.symm_apply_apply,add_sub_cancel_left,D.symm_apply_apply,Prod.eta]
  · intro y
    change (B (B.symm y.1),C (B.symm y.1)+D (D.symm (y.2-C (B.symm y.1)))) = y
    rw [B.apply_symm_apply,D.apply_symm_apply,add_sub_cancel,Prod.eta]

theorem triangularEvolutionEquiv_apply (B : X₀ ≃L[ℝ] Y₀) (D : X₁ ≃L[ℝ] Y₁)
    (C : X₀ →L[ℝ] Y₁) (u : X₀ × X₁) :
    triangularEvolutionEquiv B D C u = (B u.1,C u.1+D u.2) := rfl

theorem triangularEvolutionEquiv_symm_apply (B : X₀ ≃L[ℝ] Y₀) (D : X₁ ≃L[ℝ] Y₁)
    (C : X₀ →L[ℝ] Y₁) (f : Y₀ × Y₁) :
    (triangularEvolutionEquiv B D C).symm f = (B.symm f.1,D.symm (f.2-C (B.symm f.1))) := rfl

/-- A common inverse budget on the diagonal blocks and a common bound on
the lift term give a budget for the full inverse in the product norm. -/
theorem norm_triangularEvolutionEquiv_symm_le (B : X₀ ≃L[ℝ] Y₀) (D : X₁ ≃L[ℝ] Y₁)
    (C : X₀ →L[ℝ] Y₁) {b d c : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hB : ‖B.symm.toContinuousLinearMap‖ ≤ b) (hD : ‖D.symm.toContinuousLinearMap‖ ≤ d)
    (hC : ‖C‖ ≤ c) :
    ‖(triangularEvolutionEquiv B D C).symm.toContinuousLinearMap‖ ≤ max b (d*(1+c*b)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (hb.trans (le_max_left _ _))
  intro f
  change ‖(triangularEvolutionEquiv B D C).symm f‖ ≤ max b (d*(1+c*b))*‖f‖
  rw [triangularEvolutionEquiv_symm_apply]
  change max ‖B.symm f.1‖ ‖D.symm (f.2-C (B.symm f.1))‖ ≤ max b (d*(1+c*b))*‖f‖
  have hf₂ : ‖f.2‖ ≤ ‖f‖ := le_max_right _ _
  have h₀ : ‖B.symm f.1‖ ≤ b*‖f‖ :=
    (B.symm.toContinuousLinearMap.le_of_opNorm_le hB f.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have h₁ : ‖C (B.symm f.1)‖ ≤ c*(b*‖f‖) :=
    (C.le_of_opNorm_le hC _).trans (mul_le_mul_of_nonneg_left h₀ hc)
  have hΔ : ‖f.2-C (B.symm f.1)‖ ≤ (1+c*b)*‖f‖ :=
    (norm_sub_le _ _).trans ((add_le_add hf₂ h₁).trans_eq (by ring))
  have h₂ : ‖D.symm (f.2-C (B.symm f.1))‖ ≤ (d*(1+c*b))*‖f‖ :=
    (D.symm.toContinuousLinearMap.le_of_opNorm_le hD _).trans
      ((mul_le_mul_of_nonneg_left hΔ hd).trans_eq (by ring))
  exact max_le (h₀.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

end DufetelleMath.Analysis
