/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! Block inversion and dual transposition for a curve together with
finitely many independent spot quotes. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The derivative of the mixed market in curve and strike
coordinates. -/
noncomputable def mixedMarketBlock (A : E →L[ℝ] G) (B : F →L[ℝ] G)
    (C : E →L[ℝ] H) (D : F →L[ℝ] H) : (E × F) →L[ℝ] (G × H) :=
  (A.coprod B).prod (C.coprod D)

private noncomputable def mixedMarketStrikeInverse
    (A : E ≃L[ℝ] G) (C : E →L[ℝ] H) (S : F ≃L[ℝ] H) :
    (G × H) →L[ℝ] F :=
  (S.symm : H →L[ℝ] F).comp
    (ContinuousLinearMap.snd ℝ G H-
      (C.comp (A.symm : G →L[ℝ] E)).comp (ContinuousLinearMap.fst ℝ G H))

private noncomputable def mixedMarketBlockInverse
    (A : E ≃L[ℝ] G) (B : F →L[ℝ] G) (C : E →L[ℝ] H) (S : F ≃L[ℝ] H) :
    (G × H) →L[ℝ] (E × F) :=
  ((A.symm : G →L[ℝ] E).comp
    (ContinuousLinearMap.fst ℝ G H-B.comp (mixedMarketStrikeInverse A C S))).prod
      (mixedMarketStrikeInverse A C S)

private theorem mixedMarketBlock_apply (A : E →L[ℝ] G) (B : F →L[ℝ] G)
    (C : E →L[ℝ] H) (D : F →L[ℝ] H) (x : E × F) :
    mixedMarketBlock A B C D x = (A x.1+B x.2,C x.1+D x.2) := rfl

private theorem mixedMarketBlockInverse_apply
    (A : E ≃L[ℝ] G) (B : F →L[ℝ] G) (C : E →L[ℝ] H) (S : F ≃L[ℝ] H)
    (u : G × H) :
    let y := S.symm (u.2-C (A.symm u.1))
    mixedMarketBlockInverse A B C S u = (A.symm (u.1-B y),y) := rfl

/-- The mixed-market derivative is an equivalence as soon as the
curve derivative and the strike Schur complement are invertible. -/
noncomputable def mixedMarketBlockEquiv
    (A : E ≃L[ℝ] G) (B : F →L[ℝ] G) (C : E →L[ℝ] H) (D : F →L[ℝ] H)
    (S : F ≃L[ℝ] H) (hS : ∀ y, D y-C (A.symm (B y)) = S y) :
    (E × F) ≃L[ℝ] (G × H) :=
  ContinuousLinearEquiv.equivOfInverse (mixedMarketBlock A B C D) (mixedMarketBlockInverse A B C S)
    (by
      intro xy
      rw [mixedMarketBlock_apply,mixedMarketBlockInverse_apply]
      change (A.symm (A xy.1+B xy.2-
          B (S.symm (C xy.1+D xy.2-C (A.symm (A xy.1+B xy.2))))),
        S.symm (C xy.1+D xy.2-C (A.symm (A xy.1+B xy.2)))) = xy
      have hY : S.symm (C xy.1+D xy.2-C (A.symm (A xy.1+B xy.2))) = xy.2 := by
        rw [map_add,A.symm_apply_apply,map_add,add_sub_add_left_eq_sub,hS,S.symm_apply_apply]
      rw [hY,add_sub_cancel_right,A.symm_apply_apply])
    (by
      intro u
      rw [mixedMarketBlockInverse_apply,mixedMarketBlock_apply]
      dsimp only
      let y := S.symm (u.2-C (A.symm u.1))
      change (A (A.symm (u.1-B y))+B y,C (A.symm (u.1-B y))+D y) = u
      have hy : S y = u.2-C (A.symm u.1) := S.apply_symm_apply _
      apply Prod.ext
      · rw [A.apply_symm_apply,sub_add_cancel]
      · calc
          _ = C (A.symm u.1)+(D y-C (A.symm (B y))) := by simp only [map_sub]; abel
          _ = _ := by rw [hS,hy]; abel)

/-- After fixing the curve, the original strike direction is
corrected by the induced curve response. Its strike response is
exactly the Schur complement. -/
theorem mixedMarketBlock_curve_compensation
    (A : E ≃L[ℝ] G) (B : F →L[ℝ] G) (C : E →L[ℝ] H) (D : F →L[ℝ] H)
    (S : F ≃L[ℝ] H) (hS : ∀ y, D y-C (A.symm (B y)) = S y) (y : F) :
    mixedMarketBlock A B C D (-(A.symm (B y)),y) = (0,S y) := by
  rw [mixedMarketBlock_apply]
  apply Prod.ext
  · change A (-(A.symm (B y)))+B y = 0
    rw [map_neg,A.apply_symm_apply,neg_add_cancel]
  · change C (-(A.symm (B y)))+D y = S y
    rw [← hS,map_neg]
    abel

/-- Inverse sensitivities in the two market coordinates. -/
theorem mixedMarketBlockEquiv_symm_apply
    (A : E ≃L[ℝ] G) (B : F →L[ℝ] G) (C : E →L[ℝ] H) (D : F →L[ℝ] H)
    (S : F ≃L[ℝ] H) (hS : ∀ y, D y-C (A.symm (B y)) = S y) (u : G × H) :
    let y := S.symm (u.2-C (A.symm u.1))
    (mixedMarketBlockEquiv A B C D S hS).symm u = (A.symm (u.1-B y),y) :=
  mixedMarketBlockInverse_apply A B C S u

/-- Transposition of the block solve gives the strike risk and the
curve risk in separated coordinates, with the compensation term in
the curve adjoint. -/
theorem mixedMarketBlock_dual_price
    (A : E ≃L[ℝ] G) (B : F →L[ℝ] G) (C : E →L[ℝ] H) (D : F →L[ℝ] H)
    (S : F ≃L[ℝ] H) (hS : ∀ y, D y-C (A.symm (B y)) = S y)
    (P : E →L[ℝ] ℝ) (Q : F →L[ℝ] ℝ) (g : G) (d : H) :
    let z := (mixedMarketBlockEquiv A B C D S hS).symm (g,d)
    let strikeRisk := fun u => Q (S.symm u)-P (A.symm (B (S.symm u)))
    P z.1+Q z.2 =
      (P (A.symm g)-strikeRisk (C (A.symm g)))+strikeRisk d := by
  dsimp only
  rw [mixedMarketBlockEquiv_symm_apply]
  simp only [map_sub]
  ring

end DufetelleMath.Analysis
