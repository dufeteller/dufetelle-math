/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TriangularEvolutionInverse
import Foundations.Analysis.BoundedSectionSplit

/-! Transfer a triangular evolution inverse through bounded graph decompositions. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Y X₀ X₁ Y₀ Y₁ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]

/-- Pull the marginal and centered triangular inverse back to the
unsplit domain and load spaces. -/
noncomputable def triangularEvolutionEquivOfSplits (U : X ≃L[ℝ] X₀ × X₁)
    (F : Y ≃L[ℝ] Y₀ × Y₁) (B : X₀ ≃L[ℝ] Y₀) (D : X₁ ≃L[ℝ] Y₁) (C : X₀ →L[ℝ] Y₁) :
    X ≃L[ℝ] Y :=
  (U.trans (triangularEvolutionEquiv B D C)).trans F.symm

/-- Identification of the unsplit operator with the triangular solve. -/
theorem triangularEvolutionEquivOfSplits_eq (U : X ≃L[ℝ] X₀ × X₁)
    (F : Y ≃L[ℝ] Y₀ × Y₁) (B : X₀ ≃L[ℝ] Y₀) (D : X₁ ≃L[ℝ] Y₁) (C : X₀ →L[ℝ] Y₁)
    (A : X →L[ℝ] Y) (hA : ∀ x, F (A x) = (B (U x).1,C (U x).1+D (U x).2)) :
    (triangularEvolutionEquivOfSplits U F B D C).toContinuousLinearMap = A := by
  ext1 x
  apply F.injective
  change F (F.symm (triangularEvolutionEquiv B D C (U x))) = F (A x)
  rw [F.apply_symm_apply,triangularEvolutionEquiv_apply,hA]

/-- The diagonal inverse budget transfers with the norms of the two relevant
coordinate changes. -/
theorem norm_triangularEvolutionEquivOfSplits_symm_le (U : X ≃L[ℝ] X₀ × X₁)
    (F : Y ≃L[ℝ] Y₀ × Y₁) (B : X₀ ≃L[ℝ] Y₀) (D : X₁ ≃L[ℝ] Y₁) (C : X₀ →L[ℝ] Y₁)
    {b d c : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hB : ‖B.symm.toContinuousLinearMap‖ ≤ b) (hD : ‖D.symm.toContinuousLinearMap‖ ≤ d)
    (hC : ‖C‖ ≤ c) :
    ‖(triangularEvolutionEquivOfSplits U F B D C).symm.toContinuousLinearMap‖ ≤
      ‖U.symm.toContinuousLinearMap‖*max b (d*(1+c*b))*‖F.toContinuousLinearMap‖ := by
  let T := (triangularEvolutionEquiv B D C).symm.toContinuousLinearMap
  have hT : ‖T‖ ≤ max b (d*(1+c*b)) :=
    norm_triangularEvolutionEquiv_symm_le B D C hb hd hc hB hD hC
  change ‖U.symm.toContinuousLinearMap.comp (T.comp F.toContinuousLinearMap)‖ ≤ _
  rw [mul_assoc]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right hT (norm_nonneg _)

omit [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] in
/-- If the projected operator commutes with the marginal equation and
the restriction to zero marginal is invertible, then an arbitrary load
has a unique solution in the unsplit space. -/
theorem exists_equiv_of_intertwined_marginal
    (P : X →L[ℝ] X₀) (L : X₀ →L[ℝ] X) (Q : Y →L[ℝ] Y₀) (I : Y₀ →L[ℝ] Y)
    (hPL : P.comp L = ContinuousLinearMap.id ℝ X₀) (hQI : Q.comp I = ContinuousLinearMap.id ℝ Y₀)
    (A : X →L[ℝ] Y) (B : X₀ ≃L[ℝ] Y₀) (D : P.ker ≃L[ℝ] Q.ker)
    (hA : Q.comp A = B.toContinuousLinearMap.comp P)
    (hD : ∀ u : P.ker, (D u).val = A u.val) :
    ∃ E : X ≃L[ℝ] Y, E.toContinuousLinearMap = A := by
  let U := boundedSectionSplit P L hPL
  let F := boundedSectionSplit Q I hQI
  let C₀ := A.comp L-I.comp B.toContinuousLinearMap
  have hc : ∀ x : X₀, C₀ x ∈ Q.ker := by
    intro x
    change Q (A (L x)-I (B x)) = 0
    rw [map_sub,show Q (A (L x)) = B (P (L x)) from DFunLike.congr_fun hA _,
      show P (L x) = x from DFunLike.congr_fun hPL _,
      show Q (I (B x)) = B x from DFunLike.congr_fun hQI _,sub_self]
  let C := C₀.codRestrict Q.ker hc
  refine ⟨triangularEvolutionEquivOfSplits U F B D C,?_⟩
  apply triangularEvolutionEquivOfSplits_eq
  intro x
  have h₀ : Q (A x) = B (P x) := DFunLike.congr_fun hA _
  apply Prod.ext
  · exact h₀
  · apply Subtype.ext
    have hu : (U x).2.val = x-L (P x) := rfl
    change A x-I (Q (A x)) = A (L (P x))-I (B (P x))+(D (U x).2).val
    rw [h₀,hD,hu,map_sub]
    abel

end DufetelleMath.Analysis
