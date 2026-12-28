/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel

/-! A common space of sections gives an isomorphism between moving kernels. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Project to the kernel by subtracting a bounded section of the observation. -/
noncomputable def kernelProjectionOfSection
    (P : X →L[ℝ] Y) (L : Y →L[ℝ] X) (h : P.comp L = ContinuousLinearMap.id ℝ Y) :
    X →L[ℝ] P.ker :=
  let R := ContinuousLinearMap.id ℝ X-L.comp P
  R.codRestrict P.ker fun x => by
    change P (x-L (P x)) = 0
    rw [map_sub,show P (L (P x)) = P x from DFunLike.congr_fun h (P x),sub_self]

theorem kernelProjectionOfSection_apply_val (P : X →L[ℝ] Y) (L : Y →L[ℝ] X)
    (h : P.comp L = ContinuousLinearMap.id ℝ Y) (x : X) :
    (kernelProjectionOfSection P L h x).val = x-L (P x) := rfl

/-- Two observations with the same space of lifted sections induce a
bounded transport between their kernels. The forward correction uses the
normalization of the new observation on the common section. -/
noncomputable def kernelEquiv_of_sharedSection (P Q : X →L[ℝ] Y) (L : Y →L[ℝ] X) (E : Y ≃L[ℝ] Y)
    (hP : P.comp L = ContinuousLinearMap.id ℝ Y) (hQ : Q.comp L = E.toContinuousLinearMap) :
    P.ker ≃L[ℝ] Q.ker := by
  let L' := L.comp E.symm.toContinuousLinearMap
  have hL' : Q.comp L' = ContinuousLinearMap.id ℝ Y := by
    ext1 y
    change Q (L (E.symm y)) = y
    exact (DFunLike.congr_fun hQ (E.symm y)).trans (E.apply_symm_apply y)
  let A := (kernelProjectionOfSection Q L' hL').comp P.ker.subtypeL
  let B := (kernelProjectionOfSection P L hP).comp Q.ker.subtypeL
  refine ContinuousLinearEquiv.equivOfInverse A B ?_ ?_
  · intro x
    apply Subtype.ext
    have hx : P x.val = 0 := x.property
    change (x.val-L' (Q x.val))-L (P (x.val-L' (Q x.val))) = x.val
    rw [map_sub,hx,show P (L' (Q x.val)) = E.symm (Q x.val) from DFunLike.congr_fun hP _]
    rw [zero_sub,map_neg,sub_neg_eq_add]
    change (x.val-L (E.symm (Q x.val)))+L (E.symm (Q x.val)) = x.val
    exact sub_add_cancel _ _
  · intro y
    apply Subtype.ext
    have hy : Q y.val = 0 := y.property
    change (y.val-L (P y.val))-L' (Q (y.val-L (P y.val))) = y.val
    rw [map_sub,hy,show Q (L (P y.val)) = E (P y.val) from DFunLike.congr_fun hQ _]
    rw [zero_sub,map_neg,sub_neg_eq_add]
    change (y.val-L (P y.val))+L (E.symm (E (P y.val))) = y.val
    rw [E.symm_apply_apply,sub_add_cancel]

theorem kernelEquiv_of_sharedSection_apply_val (P Q : X →L[ℝ] Y) (L : Y →L[ℝ] X) (E : Y ≃L[ℝ] Y)
    (hP : P.comp L = ContinuousLinearMap.id ℝ Y) (hQ : Q.comp L = E.toContinuousLinearMap)
    (x : P.ker) :
    (kernelEquiv_of_sharedSection P Q L E hP hQ x).val = x.val-L (E.symm (Q x.val)) := rfl

/-- Quantitative norm control for the shared-section kernel transport. -/
theorem norm_kernelEquiv_of_sharedSection_apply_le
    (P Q : X →L[ℝ] Y) (L : Y →L[ℝ] X) (E : Y ≃L[ℝ] Y)
    (hP : P.comp L = ContinuousLinearMap.id ℝ Y) (hQ : Q.comp L = E.toContinuousLinearMap)
    (x : P.ker) :
    ‖kernelEquiv_of_sharedSection P Q L E hP hQ x‖ ≤
      (1+‖L‖*‖E.symm.toContinuousLinearMap‖*‖Q‖)*‖x‖ := by
  change ‖(kernelEquiv_of_sharedSection P Q L E hP hQ x).val‖ ≤ _
  rw [kernelEquiv_of_sharedSection_apply_val]
  calc
    _ ≤ ‖x‖+‖L (E.symm (Q x.val))‖ := norm_sub_le _ _
    _ ≤ ‖x‖+‖L‖*(‖E.symm.toContinuousLinearMap‖*(‖Q‖*‖x‖)) := by
      have h := (E.symm.toContinuousLinearMap.le_opNorm (Q x.val)).trans
        (mul_le_mul_of_nonneg_left (Q.le_opNorm x.val) (norm_nonneg _))
      exact add_le_add le_rfl ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
    _ = _ := by ring

end DufetelleMath.Analysis
