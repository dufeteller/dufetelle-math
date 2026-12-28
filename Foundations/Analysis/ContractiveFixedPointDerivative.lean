/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach

/-! Quantitative differentiation of a fixed-point branch with contractive linear part. -/

open Set Filter
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The inverse of identity minus a strictly contractive linear map
has the reciprocal gap bound in operator norm. -/
theorem exists_one_sub_inverse_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {κ : ℝ} (hκ : κ < 1) (hA : ‖A‖ ≤ κ) :
    ∃ R : E →L[ℝ] E, R*(1-A) = 1 ∧ (1-A)*R = 1 ∧ ‖R‖ ≤ (1-κ)⁻¹ := by
  obtain ⟨u,hu⟩ := isUnit_one_sub_of_norm_lt_one (hA.trans_lt hκ)
  let R : E →L[ℝ] E := ↑u⁻¹
  have hR : R*(1-A) = 1 := by rw [← hu]; exact u.inv_val
  have hL : (1-A)*R = 1 := by rw [← hu]; exact u.val_inv
  have h : R = 1+R*A := by
    have h := hR
    rw [mul_sub,mul_one] at h
    exact eq_add_of_sub_eq h
  have hB : ‖R‖ ≤ 1+‖R‖*κ := by
    conv_lhs => rw [h]
    exact (norm_add_le _ _).trans (by
      refine add_le_add (ContinuousLinearMap.norm_id_le (𝕜 := ℝ)) ?_
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
  refine ⟨R,hR,hL,?_⟩
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hκ)).mpr
  linarith only [hB]

/-- The derivative of a locally Lipschitz fixed-point branch is obtained
by solving the linearized equation. The same quadratic remainder that
controls the fixed-point update controls this derivative, with the inverse
contractivity gap. -/
theorem hasFDerivWithinAt_fixedPoint_of_quadratic_remainder
    {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : G × E → E) (u : G → E) (S : Set G) (g₀ : G) (hg₀ : g₀ ∈ S)
    (D : G × E →L[ℝ] E) {κ C M : ℝ} (hκ : κ < 1)
    (hA : ‖D.comp (ContinuousLinearMap.inr ℝ G E)‖ ≤ κ)
    (hM : 0 ≤ M)
    (hFixed : ∀ g ∈ S, Φ (g,u g) = u g)
    (hLip : ∀ g ∈ S, ‖u g-u g₀‖ ≤ C*‖g-g₀‖)
    (hRem : ∀ g ∈ S,
      ‖Φ (g,u g)-Φ (g₀,u g₀)-D (g-g₀,u g-u g₀)‖ ≤ M*‖(g-g₀,u g-u g₀)‖^2) :
    ∃ R : E →L[ℝ] E,
      R*(1-D.comp (ContinuousLinearMap.inr ℝ G E)) = 1 ∧
      (1-D.comp (ContinuousLinearMap.inr ℝ G E))*R = 1 ∧
      ‖R‖ ≤ (1-κ)⁻¹ ∧
      HasFDerivWithinAt u (R.comp (D.comp (ContinuousLinearMap.inl ℝ G E))) S g₀ ∧
      ∀ g ∈ S, ‖u g-u g₀-(R.comp (D.comp (ContinuousLinearMap.inl ℝ G E))) (g-g₀)‖ ≤
        ((1-κ)⁻¹*M*(max 1 C)^2)*‖g-g₀‖^2 := by
  let A := D.comp (ContinuousLinearMap.inr ℝ G E)
  let B := D.comp (ContinuousLinearMap.inl ℝ G E)
  obtain ⟨R,hR,hL,hRN⟩ := exists_one_sub_inverse_norm_le A hκ hA
  let c₀ := (1-κ)⁻¹*M*(max 1 C)^2
  have hError (g : G) (hg : g ∈ S) :
      ‖u g-u g₀-(R.comp B) (g-g₀)‖ ≤ c₀*‖g-g₀‖^2 := by
    let δg := g-g₀
    let δu := u g-u g₀
    have hSplit : D (δg,δu) = B δg+A δu := by
      rw [show (δg,δu) = ContinuousLinearMap.inl ℝ G E δg+
        ContinuousLinearMap.inr ℝ G E δu from by simp]
      exact D.map_add _ _
    have hID : R ((1-A) δu) = δu := by
      have h := congrArg (fun L : E →L[ℝ] E => L δu) hR
      exact h
    have he : δu-R (B δg) = R (δu-D (δg,δu)) := by
      have hi : R (δu-A δu) = δu := hID
      calc
        _ = R (δu-A δu)-R (B δg) := by rw [hi]
        _ = R ((δu-A δu)-B δg) := (R.map_sub _ _).symm
        _ = _ := by rw [hSplit]; congr 1; abel
    have hProd : ‖(δg,δu)‖ ≤ max 1 C*‖δg‖ := by
      change max ‖δg‖ ‖δu‖ ≤ _
      exact max_le (by nth_rw 1 [← one_mul ‖δg‖]; gcongr; exact le_max_left _ _)
        ((hLip g hg).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    have hRem' : ‖δu-D (δg,δu)‖ ≤ M*‖(δg,δu)‖^2 := by
      simpa only [hFixed g hg,hFixed g₀ hg₀] using hRem g hg
    change ‖δu-R (B δg)‖ ≤ _
    rw [he]
    calc
      _ ≤ ‖R‖*‖δu-D (δg,δu)‖ := R.le_opNorm _
      _ ≤ (1-κ)⁻¹*(M*‖(δg,δu)‖^2) :=
        mul_le_mul hRN hRem' (norm_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hκ.le))
      _ ≤ (1-κ)⁻¹*(M*(max 1 C*‖δg‖)^2) := by gcongr
      _ = _ := by dsimp only [δg,c₀]; ring
  refine ⟨R,hR,hL,hRN,?_,hError⟩
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hC₀ : ContinuousWithinAt (fun g : G => c₀*‖g-g₀‖) S g₀ :=
    (continuous_const.mul ((continuous_id.sub continuous_const).norm)).continuousAt.continuousWithinAt
  have hSmall : Tendsto (fun g : G => c₀*‖g-g₀‖) (𝓝[S] g₀) (𝓝 0) := by
    change Tendsto _ _ (𝓝 (c₀*‖g₀-g₀‖)) at hC₀
    simpa only [sub_self,norm_zero,mul_zero] using hC₀
  filter_upwards [eventually_mem_nhdsWithin,hSmall.eventually_lt_const hε] with g hg hNear
  change ‖u g-u g₀-(R.comp B) (g-g₀)‖ ≤ ε*‖g-g₀‖
  calc
    _ ≤ c₀*‖g-g₀‖^2 := hError g hg
    _ = (c₀*‖g-g₀‖)*‖g-g₀‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hNear.le (norm_nonneg _)

/-- The two linearized responses to a parameter differ by the change
of the forcing and the change of the feedback operator. The latter
costs two powers of the reciprocal contractivity gap. -/
theorem norm_fixedPoint_linearResponse_sub_le {G E : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A₁ A₂ R₁ R₂ : E →L[ℝ] E) (B₁ B₂ : G →L[ℝ] E)
    {C : ℝ} (hC : 0 ≤ C) (hR₁ : ‖R₁‖ ≤ C) (hR₂ : ‖R₂‖ ≤ C)
    (h₁ : (1-A₁)*R₁ = 1) (h₂ : R₂*(1-A₂) = 1) :
    ‖R₂.comp B₂-R₁.comp B₁‖ ≤ C*‖B₂-B₁‖+C^2*‖A₂-A₁‖*‖B₁‖ := by
  have hA : R₂-R₁ = R₂*(A₂-A₁)*R₁ := by
    calc
      _ = R₂*((1-A₁)*R₁)-(R₂*(1-A₂))*R₁ := by rw [h₁,h₂,mul_one,one_mul]
      _ = _ := by noncomm_ring
  have hR : ‖R₂-R₁‖ ≤ C^2*‖A₂-A₁‖ := by
    rw [hA]
    calc
      _ ≤ ‖R₂*(A₂-A₁)‖*‖R₁‖ := norm_mul_le _ _
      _ ≤ (‖R₂‖*‖A₂-A₁‖)*‖R₁‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (C*‖A₂-A₁‖)*C := by gcongr
      _ = _ := by ring
  have hSplit : R₂.comp B₂-R₁.comp B₁ = R₂.comp (B₂-B₁)+(R₂-R₁).comp B₁ := by
    ext x
    change R₂ (B₂ x)-R₁ (B₁ x) = R₂ (B₂ x-B₁ x)+(R₂ (B₁ x)-R₁ (B₁ x))
    rw [R₂.map_sub]
    abel
  rw [hSplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hR₂ (norm_nonneg _))
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _))

end DufetelleMath.Analysis
