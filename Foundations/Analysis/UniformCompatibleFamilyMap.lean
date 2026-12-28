/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformCompatibleFamily

/-! Coordinate maps of uniformly bounded compatible families. -/

open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {ι : Type*} {E E' : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]

variable (A : ∀ i, E i →L[ℝ] E' i) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖A i‖ ≤ C)

/-- A uniformly bounded family of coordinate maps acts on the supremum-norm space. -/
noncomputable def lpInftyCoordinateMap : lp E ⊤ →L[ℝ] lp E' ⊤ := by
  let eval (u : lp E ⊤) : lp E' ⊤ :=
    ⟨fun i => A i (u i),memℓp_infty ⟨C*‖u‖,by
      rintro _ ⟨i,rfl⟩
      exact ((A i).le_of_opNorm_le (hA i) _).trans
        (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero u i) hC)⟩⟩
  let L : lp E ⊤ →ₗ[ℝ] lp E' ⊤ :=
    { toFun := eval
      map_add' u v := by
        apply lp.ext
        funext i
        exact (A i).map_add (u i) (v i)
      map_smul' c u := by
        apply lp.ext
        funext i
        exact (A i).map_smul c (u i) }
  exact L.mkContinuous C fun u =>
    lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg _)) fun i =>
      ((A i).le_of_opNorm_le (hA i) _).trans
        (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero u i) hC)

/-- Coordinate evaluation commutes with the supremum-norm map. -/
theorem lpInftyCoordinateMap_apply (u : lp E ⊤) (i : ι) : lpInftyCoordinateMap A hC hA u i = A i (u i) := rfl

/-- The uniform coordinate bound is an operator norm bound on the family map. -/
theorem norm_lpInftyCoordinateMap_le : ‖lpInftyCoordinateMap A hC hA‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  apply lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg _))
  intro i
  rw [lpInftyCoordinateMap_apply]
  exact ((A i).le_of_opNorm_le (hA i) _).trans
    (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero u i) hC)

variable {P : ∀ i j, E i →L[ℝ] E j} {P' : ∀ i j, E' i →L[ℝ] E' j}
    (h : ∀ i j u, P' i j (A i u) = A j (P i j u))

/-- Commuting coordinate maps preserve compatibility of bounded families. -/
noncomputable def uniformCompatibleFamilyMap : uniformCompatibleFamily P →L[ℝ] uniformCompatibleFamily P' :=
  ((lpInftyCoordinateMap A hC hA).comp (uniformCompatibleFamily P).subtypeL).codRestrict _ fun u => by
    apply (mem_uniformCompatibleFamily_iff P' _).mpr
    intro i j
    change P' i j (A i (u.val i)) = A j (u.val j)
    exact (h i j _).trans (congrArg (A j) ((mem_uniformCompatibleFamily_iff P u.val).mp u.prop i j))

/-- At each coordinate the map of compatible families is the chosen local map. -/
theorem uniformCompatibleFamilyMap_apply (u : uniformCompatibleFamily P) (i : ι) :
    (uniformCompatibleFamilyMap A hC hA h u).val i = A i (u.val i) := rfl

/-- Compatibility does not change the operator norm bound. -/
theorem norm_uniformCompatibleFamilyMap_le : ‖uniformCompatibleFamilyMap A hC hA h‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  exact (lpInftyCoordinateMap A hC hA).le_of_opNorm_le (norm_lpInftyCoordinateMap_le A hC hA) u.val

end DufetelleMath.Analysis
