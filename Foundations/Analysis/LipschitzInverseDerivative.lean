/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedResidual
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic

/-! Quantitative regularity of the derivative of a local inverse. -/

open Set Filter Metric
open scoped Topology NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Subtracting two inverse derivatives costs the product of their
two inverse norms. -/
theorem norm_continuousLinearEquiv_symm_sub_le (A B : E ≃L[ℝ] F) :
    ‖(A.symm : F →L[ℝ] E)-(B.symm : F →L[ℝ] E)‖ ≤
      ‖(A.symm : F →L[ℝ] E)‖*‖(B : E →L[ℝ] F)-(A : E →L[ℝ] F)‖*‖(B.symm : F →L[ℝ] E)‖ := by
  let X := ((A.symm : F →L[ℝ] E).comp ((B : E →L[ℝ] F)-(A : E →L[ℝ] F))).comp (B.symm : F →L[ℝ] E)
  have hEq : (A.symm : F →L[ℝ] E)-(B.symm : F →L[ℝ] E) = X := by
    apply ContinuousLinearMap.ext
    intro x
    change A.symm x-B.symm x = A.symm (B (B.symm x)-A (B.symm x))
    rw [B.apply_symm_apply,map_sub,A.symm_apply_apply]
  rw [hEq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

/-- On an open market set, an inverse with a Lipschitz estimate and
uniformly invertible forward derivatives is C¹,¹. The same inverse
norm L for the parameter response and for the derivative gives
the Lipschitz constant L³H for the derivative. -/
theorem inverse_hasLipschitzDerivative_on_open
    (f : E → F) (g : F → E) (V : Set F) (A : F → E ≃L[ℝ] F) {L H : ℝ}
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hV : IsOpen V)
    (hFg : ∀ y ∈ V, f (g y) = y)
    (hMap : ∀ y ∈ V, ∀ z ∈ V, ‖g y-g z‖ ≤ L*‖y-z‖)
    (hA : ∀ y ∈ V, HasFDerivAt f (A y : E →L[ℝ] F) (g y))
    (hInv : ∀ y ∈ V, ‖((A y).symm : F →L[ℝ] E)‖ ≤ L)
    (hMod : ∀ y ∈ V, ∀ z ∈ V, ‖(A z : E →L[ℝ] F)-(A y : E →L[ℝ] F)‖ ≤ H*‖g y-g z‖) :
    (∀ y ∈ V, HasFDerivAt g ((A y).symm : F →L[ℝ] E) y) ∧
      (∀ y ∈ V, ∀ z ∈ V, ‖((A y).symm : F →L[ℝ] E)-((A z).symm : F →L[ℝ] E)‖ ≤
        (L^3*H)*‖y-z‖) := by
  have hLip : LipschitzOnWith ⟨L,hL⟩ g V :=
    (lipschitzOnWith_iff_norm_sub_le).2 (fun y hy z hz => hMap y hy z hz)
  constructor
  · intro y hy
    exact HasFDerivAt.of_local_left_inverse
      ((hLip.continuousOn y hy).continuousAt (hV.mem_nhds hy)) (hA y hy)
      (mem_of_superset (hV.mem_nhds hy) fun u hu => hFg u hu)
  · intro y hy z hz
    have hA' := (hMod y hy z hz).trans (mul_le_mul_of_nonneg_left (hMap y hy z hz) hH)
    calc
      _ ≤ ‖((A y).symm : F →L[ℝ] E)‖*‖(A z : E →L[ℝ] F)-(A y : E →L[ℝ] F)‖*
          ‖((A z).symm : F →L[ℝ] E)‖ := norm_continuousLinearEquiv_symm_sub_le _ _
      _ ≤ L*(H*(L*‖y-z‖))*L :=
        mul_le_mul (mul_le_mul (hInv y hy) hA' (norm_nonneg _) hL)
          (hInv z hz) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Relative closeness to the reference derivative gives an
explicit inverse norm bound through the Neumann estimate. -/
theorem exists_equiv_of_preconditioned_derivative_bound [CompleteSpace E]
    (J : E ≃L[ℝ] F) (D : E →L[ℝ] F)
    (hQ : ‖ContinuousLinearMap.id ℝ E-(J.symm : F →L[ℝ] E).comp D‖ ≤ 1/2) :
    ∃ A : E ≃L[ℝ] F, (A : E →L[ℝ] F) = D ∧
      ‖(A.symm : F →L[ℝ] E)‖ ≤ 2*‖(J.symm : F →L[ℝ] E)‖ := by
  let Q := ContinuousLinearMap.id ℝ E-(J.symm : F →L[ℝ] E).comp D
  let U := Units.oneSub Q (hQ.trans_lt (by norm_num))
  let W := ContinuousLinearEquiv.ofUnit U
  let A := W.trans J
  have hU : (↑U : E →L[ℝ] E) = (J.symm : F →L[ℝ] E).comp D := by
    rw [Units.val_oneSub]
    change ContinuousLinearMap.id ℝ E-(ContinuousLinearMap.id ℝ E-(J.symm : F →L[ℝ] E).comp D) = _
    abel
  have hEq : (A : E →L[ℝ] F) = D := by
    ext x
    change J ((↑U : E →L[ℝ] E) x) = D x
    rw [hU,ContinuousLinearMap.comp_apply]
    exact J.apply_symm_apply (D x)
  let N : E →L[ℝ] E := ↑U⁻¹
  have hN : N = 1+Q*N := by
    have h : (1-Q)*N = 1 := by rw [← Units.val_oneSub Q (hQ.trans_lt (by norm_num))]; exact U.val_inv
    rw [sub_mul,one_mul] at h
    exact sub_eq_iff_eq_add.mp h
  have hNnorm : ‖N‖ ≤ 2 := by
    have h := calc
      ‖N‖ = ‖1+Q*N‖ := congrArg norm hN
      _ ≤ ‖(1:E →L[ℝ] E)‖+‖Q*N‖ := norm_add_le _ _
      _ ≤ 1+(1/2)*‖N‖ := add_le_add ContinuousLinearMap.norm_id_le
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)))
    linarith only [h]
  refine ⟨A,hEq,?_⟩
  change ‖N.comp (J.symm : F →L[ℝ] E)‖ ≤ _
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hNnorm (norm_nonneg _))

/-- The preconditioned closed-ball solve produces a local C¹,¹
inverse on the explicit open ball in market coordinates. -/
theorem exists_preconditioned_inverse_C11 [CompleteSpace E]
    (Q : E → F) (DQ : E → E →L[ℝ] F) (J : E ≃L[ℝ] F) {r L H : ℝ}
    (hr : 0 < r) (hL : 0 < L) (hH : 0 ≤ H) (hInv : ‖(J.symm : F →L[ℝ] E)‖ ≤ L)
    (hD : ∀ x ∈ closedBall (0:E) r, HasFDerivAt Q (DQ x) x)
    (hPre : ∀ x ∈ closedBall (0:E) r,
      ‖ContinuousLinearMap.id ℝ E-(J.symm : F →L[ℝ] E).comp (DQ x)‖ ≤ 1/2)
    (hMod : ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r, ‖DQ x-DQ y‖ ≤ H*‖x-y‖) :
    let V := ball (0:F) (r/(2*L))
    ∃ inv : F → E, ∃ Dinv : F → F →L[ℝ] E,
      (∀ y ∈ V, inv y ∈ closedBall (0:E) r ∧ Q (inv y)-Q 0 = y ∧
        HasFDerivAt inv (Dinv y) y ∧ ‖inv y‖ ≤ 2*L*‖y‖) ∧
      (∀ y ∈ V, ∀ z ∈ V, ‖Dinv y-Dinv z‖ ≤ 8*L^3*H*‖y-z‖) := by
  classical
  dsimp only
  let V := ball (0:F) (r/(2*L))
  have hSol (y : F) (hy : y ∈ V) :
      ∃ x ∈ closedBall (0:E) r, Q x-Q 0 = y ∧
        ∀ z ∈ closedBall (0:E) r, ‖z-x‖ ≤ ‖J.symm (Q z-Q 0-y)‖/(1/2) := by
    let G := fun x => Q x-Q 0-y
    have hRes : ‖J.symm (G 0)‖ ≤ (1-((1/2:ℝ≥0):ℝ))*r := by
      rw [show G 0 = -y from by simp [G],map_neg,norm_neg]
      have he := (ContinuousLinearMap.le_opNorm (J.symm : F →L[ℝ] E) y).trans
        (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
      have hy' := (lt_div_iff₀ (show 0 < 2*L by positivity)).1 (mem_ball_zero_iff.mp hy)
      change ‖J.symm y‖ ≤ L*‖y‖ at he
      norm_num at ⊢
      linarith only [he,hy']
    obtain ⟨x,hx,hxG,hRes'⟩ :=
      exists_zero_of_preconditioned_residual G DQ J.symm 0 hr.le (q := (1/2:ℝ≥0))
        (by norm_num) (fun x hx => (((hD x hx).sub_const (Q 0)).sub_const y).hasFDerivWithinAt)
        (by simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hPre) hRes
    refine ⟨x,hx,sub_eq_zero.mp hxG,fun z hz => ?_⟩
    have hh := hRes' z hz
    simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,
      show (1:ℝ)-1/2 = 1/2 by norm_num] at hh
    exact hh
  choose x hx hxQ hxRes using hSol
  let g : F → E := fun y => if hy : y ∈ V then x y hy else 0
  have hg (y : F) (hy : y ∈ V) : g y ∈ closedBall (0:E) r ∧ Q (g y)-Q 0 = y := by
    simpa only [g,dite_eq_left hy] using And.intro (hx y hy) (hxQ y hy)
  have hResidual (y : F) (hy : y ∈ V) (z : E) (hz : z ∈ closedBall (0:E) r) :
      ‖z-g y‖ ≤ ‖J.symm (Q z-Q 0-y)‖/(1/2) := by
    simpa only [g,dite_eq_left hy] using hxRes y hy z hz
  have hEst (y : F) (hy : y ∈ V) (z : E) (hz : z ∈ closedBall (0:E) r) :
      ‖z-g y‖ ≤ 2*L*‖Q z-Q 0-y‖ := by
    have hh := (ContinuousLinearMap.le_opNorm (J.symm : F →L[ℝ] E) (Q z-Q 0-y)).trans
      (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
    change ‖J.symm (Q z-Q 0-y)‖ ≤ L*‖Q z-Q 0-y‖ at hh
    have hh' := hResidual y hy z hz
    linarith only [hh,hh']
  have hLips (y : F) (hy : y ∈ V) (z : F) (hz : z ∈ V) :
      ‖g y-g z‖ ≤ 2*L*‖y-z‖ := by
    have he := hEst z hz (g y) (hg y hy).1
    rwa [(hg y hy).2] at he
  have hEq (y : F) (hy : y ∈ V) :=
    exists_equiv_of_preconditioned_derivative_bound J (DQ (g y)) (hPre _ (hg y hy).1)
  choose A₀ hA₀ hAnorm using hEq
  let A (y : F) : E ≃L[ℝ] F := if hy : y ∈ V then A₀ y hy else J
  have hA (y : F) (hy : y ∈ V) : (A y : E →L[ℝ] F) = DQ (g y) := by
    simpa only [A,dite_eq_left hy] using hA₀ y hy
  have hAInv (y : F) (hy : y ∈ V) : ‖((A y).symm : F →L[ℝ] E)‖ ≤ 2*L := by
    have hBound : ‖((A y).symm : F →L[ℝ] E)‖ ≤ 2*‖(J.symm : F →L[ℝ] E)‖ := by
      simpa only [A,dite_eq_left hy] using hAnorm y hy
    exact hBound.trans (mul_le_mul_of_nonneg_left hInv (by norm_num))
  have hMap y (hy : y ∈ V) : Q (g y)-Q 0 = y := (hg y hy).2
  have hRegular := inverse_hasLipschitzDerivative_on_open (fun x => Q x-Q 0) g V A
    (show 0 ≤ 2*L by positivity) hH isOpen_ball hMap hLips
    (fun y hy => by rw [hA y hy]; exact (hD _ (hg y hy).1).sub_const _)
    hAInv (fun y hy z hz => by
      rw [hA y hy,hA z hz,norm_sub_rev (g y) (g z)]
      exact hMod _ (hg z hz).1 _ (hg y hy).1)
  refine ⟨g, fun y => ((A y).symm : F →L[ℝ] E), ?_, ?_⟩
  · intro y hy
    have hh := hEst y hy 0 (mem_closedBall_self hr.le)
    rw [zero_sub,norm_neg,sub_self,zero_sub,norm_neg] at hh
    exact ⟨(hg y hy).1,hMap y hy,hRegular.1 y hy,hh⟩
  · intro y hy z hz
    exact (hRegular.2 y hy z hz).trans_eq (by ring)

end DufetelleMath.Analysis
