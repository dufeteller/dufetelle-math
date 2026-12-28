/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakFiniteJetGraph
import Foundations.Analysis.UniformCompatibleFamilyMap

/-! Transporting weak finite jets through maps that commute with their weak tests. -/

open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {ι E E' F F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {value derivTest : ι → E →L[ℝ] F} {value' derivTest' : ι → E' →L[ℝ] F'}

variable (n : ℕ) (A : E →L[ℝ] E') (B : ι → F →L[ℝ] F')
    (hv : ∀ φ u, value' φ (A u) = B φ (value φ u))
    (hd : ∀ φ u, derivTest' φ (A u) = B φ (derivTest φ u))

/-- A map that commutes with the value and derivative tests acts at each order of the weak jet. -/
noncomputable def weakFiniteJetGraphMap : weakFiniteJetGraph n value derivTest →L[ℝ]
    weakFiniteJetGraph n value' derivTest' :=
  let M := lpInftyCoordinateMap (fun _ : Fin (n+1) => A) (norm_nonneg A) (fun _ => le_rfl)
  (M.comp (weakFiniteJetGraph n value derivTest).subtypeL).codRestrict _ fun u => by
    apply (mem_weakFiniteJetGraph_iff n value' derivTest' _).mpr
    intro k φ
    change value' φ (A (u.val k.succ)) = derivTest' φ (A (u.val k.castSucc))
    exact (hv φ _).trans ((congrArg (B φ) ((mem_weakFiniteJetGraph_iff n value derivTest u.val).mp u.prop k φ)).trans
      (hd φ _).symm)

/-- A transported weak derivative is the image of the corresponding derivative. -/
theorem weakFiniteJetGraphMap_apply (u : weakFiniteJetGraph n value derivTest) (k : Fin (n+1)) :
    (weakFiniteJetGraphMap n A B hv hd u).val k = A (u.val k) := rfl

/-- The order-independent weak jet map bound is the norm of the state map. -/
theorem norm_weakFiniteJetGraphMap_le : ‖weakFiniteJetGraphMap n A B hv hd‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  let M := lpInftyCoordinateMap (fun _ : Fin (n+1) => A) (norm_nonneg A) (fun _ => le_rfl)
  exact M.le_of_opNorm_le (norm_lpInftyCoordinateMap_le (fun _ : Fin (n+1) => A) (norm_nonneg A) (fun _ => le_rfl)) u.val

end DufetelleMath.Analysis
