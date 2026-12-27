/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TwoCoordinateEvolutionSolve

/-! Uniform inverse budgets extracted from the two equations of a triangular evolution. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Y X₀ X₁ Y₀ Y₁ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]

/-- The off-diagonal coupling is controlled by the norm of the full
operator and the two changes of coordinates used to observe that block. -/
theorem norm_splitEvolutionCoupling_le (U : X ≃L[ℝ] X₀ × X₁) (F : Y ≃L[ℝ] Y₀ × Y₁)
    (A : X →L[ℝ] Y) :
    ‖splitEvolutionCoupling U F A‖ ≤ ‖F.toContinuousLinearMap‖*‖A‖*‖U.symm.toContinuousLinearMap‖ := by
  let P := ContinuousLinearMap.snd ℝ Y₀ Y₁
  let I := ContinuousLinearMap.inl ℝ X₀ X₁
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (norm_snd_le x).trans_eq (one_mul _).symm
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change ‖(x,(0 : X₁))‖ ≤ 1*‖x‖
    simp
  have hp : ‖P.comp F.toContinuousLinearMap‖ ≤ ‖F.toContinuousLinearMap‖ :=
    (P.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans_eq (one_mul _))
  have hi : ‖U.symm.toContinuousLinearMap.comp I‖ ≤ ‖U.symm.toContinuousLinearMap‖ :=
    (U.symm.toContinuousLinearMap.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left hI (norm_nonneg _)).trans_eq (mul_one _))
  let C := A.comp (U.symm.toContinuousLinearMap.comp I)
  have hc : ‖C‖ ≤ ‖A‖*‖U.symm.toContinuousLinearMap‖ :=
    (A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  change ‖(P.comp F.toContinuousLinearMap).comp C‖ ≤ _
  exact ((P.comp F.toContinuousLinearMap).opNorm_comp_le C).trans
    ((mul_le_mul hp hc (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))

/-- Common diagonal inverse, full-operator and coordinate budgets give a
common bound on the triangular inverse for any member of the family. -/
theorem exists_splitEvolutionEquiv_with_uniform_budget
    (U : X ≃L[ℝ] X₀ × X₁) (F : Y ≃L[ℝ] Y₀ × Y₁)
    (A : X →L[ℝ] Y) (B : X₀ ≃L[ℝ] Y₀) (D : X₁ ≃L[ℝ] Y₁)
    (hB : ∀ x, (F (A x)).1 = B (U x).1)
    (hD : ∀ x, (F (A (U.symm (0,x)))).2 = D x)
    {B₀ D₀ C₀ C₁ M : ℝ}
    (h₀ : ‖B.symm.toContinuousLinearMap‖ ≤ B₀) (h₁ : ‖D.symm.toContinuousLinearMap‖ ≤ D₀)
    (hU : ‖U.symm.toContinuousLinearMap‖ ≤ C₀) (hF : ‖F.toContinuousLinearMap‖ ≤ C₁) (hA : ‖A‖ ≤ M) :
    ∃ E : X ≃L[ℝ] Y, E.toContinuousLinearMap = A ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ C₀*max B₀ (D₀*(1+C₁*M*C₀*B₀))*C₁ := by
  obtain ⟨E,hE,hbound⟩ := exists_splitEvolutionEquiv U F A B D hB hD
  have hD₀ : 0 ≤ D₀ := (norm_nonneg D.symm.toContinuousLinearMap).trans h₁
  have hB₀ : 0 ≤ B₀ := (norm_nonneg B.symm.toContinuousLinearMap).trans h₀
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans hU
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans hF
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  have hCoupling : ‖splitEvolutionCoupling U F A‖ ≤ C₁*M*C₀ := by
    refine (norm_splitEvolutionCoupling_le U F A).trans ?_
    gcongr
  refine ⟨E,hE,hbound.trans ?_⟩
  gcongr

end DufetelleMath.Analysis
