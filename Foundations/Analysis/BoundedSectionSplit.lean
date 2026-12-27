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

/-! Splitting a continuous marginal projection by a bounded section. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A bounded marginal map and its bounded section split a state into
its marginal coordinate and a remainder in the kernel. -/
noncomputable def boundedSectionSplit (P : X →L[ℝ] Y) (L : Y →L[ℝ] X)
    (h : P.comp L = ContinuousLinearMap.id ℝ Y) : X ≃L[ℝ] Y × P.ker := by
  have hl (y : Y) : P (L y) = y := DFunLike.congr_fun h y
  let R := ContinuousLinearMap.id ℝ X - L.comp P
  have hc (x : X) : R x ∈ P.ker := by
    change P (x-L (P x)) = 0
    rw [map_sub,hl,sub_self]
  let A := P.prod (R.codRestrict P.ker hc)
  let I := L.comp (ContinuousLinearMap.fst ℝ Y P.ker)+
    P.ker.subtypeL.comp (ContinuousLinearMap.snd ℝ Y P.ker)
  refine ContinuousLinearEquiv.equivOfInverse A I ?_ ?_
  · intro x
    change L (P x)+(x-L (P x)) = x
    abel
  · intro y
    have hp : P (L y.1+y.2.val) = y.1 := by
      have h₂ : P y.2.val = 0 := y.2.property
      rw [map_add,hl,h₂,add_zero]
    apply Prod.ext hp
    apply Subtype.ext
    change (L y.1+y.2.val)-L (P (L y.1+y.2.val)) = y.2.val
    rw [hp]
    abel

theorem boundedSectionSplit_marginal (P : X →L[ℝ] Y) (L : Y →L[ℝ] X)
    (h : P.comp L = ContinuousLinearMap.id ℝ Y) (x : X) :
    (boundedSectionSplit P L h x).1 = P x := rfl

theorem boundedSectionSplit_centered (P : X →L[ℝ] Y) (L : Y →L[ℝ] X)
    (h : P.comp L = ContinuousLinearMap.id ℝ Y) (x : X) :
    (boundedSectionSplit P L h x).2.val = x-L (P x) := rfl

theorem boundedSectionSplit_symm_apply (P : X →L[ℝ] Y) (L : Y →L[ℝ] X)
    (h : P.comp L = ContinuousLinearMap.id ℝ Y) (y : Y × P.ker) :
    (boundedSectionSplit P L h).symm y = L y.1+y.2.val := rfl

end DufetelleMath.Analysis
