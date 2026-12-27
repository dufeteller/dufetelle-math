/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedTaylorInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Improved capacity from radial integration of the preconditioned
derivative instead of using its worst-case norm throughout the ball. -/

open Metric Set
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- The numerically stable smaller quadratic root fits inside the
original contractive radius and handles zero centered curvature. -/
theorem radial_quadratic_capacity {a H r s : ℝ} (ha : 0 < a) (hH : 0 ≤ H)
    (hs : 0 ≤ s)
    (hSmall : H*r < a) (hCap : s ≤ a*r-H*r^2/2) :
    let v := 2*s/(a+Real.sqrt (a^2-2*H*s))
    0 ≤ v ∧ v ≤ r ∧ s+H*v^2/2 = a*v := by
  intro v
  let d := Real.sqrt (a^2-2*H*s)
  have hx : 0 < a-H*r := sub_pos.mpr hSmall
  have hdPos : 0 < a^2-2*H*s := by
    have hh := mul_le_mul_of_nonneg_left hCap (by positivity : 0 ≤ 2*H)
    nlinarith only [hh,sq_pos_of_pos hx]
  have hd : 0 < d := Real.sqrt_pos.mpr hdPos
  have hSq : d^2 = a^2-2*H*s := Real.sq_sqrt hdPos.le
  have hD : 0 < a+d := add_pos ha hd
  change 0 ≤ 2*s/(a+d) ∧ 2*s/(a+d) ≤ r ∧ s+H*(2*s/(a+d))^2/2 = a*(2*s/(a+d))
  have hHv : H*(2*s/(a+d)) = a-d := by
    field_simp [hD.ne']
    nlinarith only [hSq]
  have hEq : s+H*(2*s/(a+d))^2/2 = a*(2*s/(a+d)) := by
    field_simp [hD.ne']
    linear_combination s*hSq
  refine ⟨by positivity,?_,hEq⟩
  by_contra! hvr
  have hGap : 0 < a-H*((2*s/(a+d))+r)/2 := by
    rw [mul_add,hHv]
    linarith only [hSmall,hd]
  have hProd := mul_pos hGap (sub_pos.mpr hvr)
  nlinarith only [hProd,hCap,hEq]

/-- A preconditioned equation with a linear centered derivative budget
uses the larger radially integrated capacity. At its root the price
tail has the exact quadratic factor one half. -/
theorem exists_calibration_of_radial_quadratic_capacity
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : E → F) (DQ : E → E →L[ℝ] F) (B : F ≃L[ℝ] E)
    (P : E → ℝ) (DP : E → E →L[ℝ] ℝ) (l : F →L[ℝ] ℝ) (d : F)
    {e₀ H M r : ℝ} (he : 0 ≤ e₀) (hH : 0 ≤ H) (hr : 0 ≤ r)
    (hq : e₀+H*r < 1)
    (hQ : ∀ x ∈ closedBall (0:E) r, HasFDerivAt Q (DQ x) x)
    (hP : ∀ x ∈ closedBall (0:E) r, HasFDerivAt P (DP x) x)
    (hQC : ContinuousOn DQ (closedBall (0:E) r)) (hPC : ContinuousOn DP (closedBall (0:E) r))
    (hZero : ‖ContinuousLinearMap.id ℝ E-B.toContinuousLinearMap.comp (DQ 0)‖ ≤ e₀)
    (hMod : ∀ x ∈ closedBall (0:E) r,
      ‖B.toContinuousLinearMap.comp (DQ x-DQ 0)‖ ≤ H*‖x‖)
    (hDual : DP 0 = l.comp (DQ 0))
    (hPrice : ∀ x ∈ closedBall (0:E) r, ‖DP x-l.comp (DQ x)‖ ≤ M*‖x‖)
    (hRes : ‖B d‖ ≤ (1-e₀)*r-H*r^2/2) :
    let v := 2*‖B d‖/(1-e₀+Real.sqrt ((1-e₀)^2-2*H*‖B d‖))
    ∃ x ∈ closedBall (0:E) v, Q x-Q 0 = d ∧
      (∀ y ∈ closedBall (0:E) r, Q y-Q 0 = d → y = x) ∧
      (∀ y ∈ closedBall (0:E) r, ‖y-x‖ ≤ ‖B (Q y-Q 0-d)‖/(1-(e₀+H*r))) ∧
      |P x-P 0-l d| ≤ M/2*‖x‖^2 := by
  intro v
  have hOne : 0 < 1-e₀ := by linarith only [hq,mul_nonneg hH hr]
  have hHR : H*r < 1-e₀ := by linarith only [hq]
  obtain ⟨hv,hvr,hRad⟩ := radial_quadratic_capacity hOne hH (norm_nonneg (B d)) hHR hRes
  let A := fun x => x-B (Q x-Q 0)
  let A' := fun x => ContinuousLinearMap.id ℝ E-B.toContinuousLinearMap.comp (DQ x)
  let N := fun x => A x+B d
  let q : ℝ≥0 := ⟨e₀+H*r,add_nonneg he (mul_nonneg hH hr)⟩
  have hA (x : E) (hx : x ∈ closedBall (0:E) r) : HasFDerivAt A (A' x) x :=
    (hasFDerivAt_id x).sub (B.toContinuousLinearMap.hasFDerivAt.comp x ((hQ x hx).sub_const (Q 0)))
  have hAC : ContinuousOn A' (closedBall (0:E) r) := by
    dsimp only [A']
    fun_prop
  have hCent (x : E) (hx : x ∈ closedBall (0:E) r) : ‖A' x-A' 0‖ ≤ H*‖x‖ := by
    have hE : A' x-A' 0 = -(B.toContinuousLinearMap.comp (DQ x-DQ 0)) := by
      dsimp only [A']
      rw [ContinuousLinearMap.comp_sub]
      abel
    exact hE ▸ (by rw [norm_neg]; exact hMod x hx)
  have hN (x : E) (hx : x ∈ closedBall (0:E) r) : HasFDerivAt N (A' x) x :=
    (hA x hx).add_const _
  have hLipschitz : LipschitzOnWith q N (closedBall (0:E) r) := by
    apply (convex_closedBall (0:E) r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun x hx => (hN x hx).hasFDerivWithinAt)
    intro x hx
    have hBound : ‖A' x‖ ≤ e₀+H*r := by
      calc
        ‖A' x‖ = ‖(A' x-A' 0)+A' 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖A' x-A' 0‖+‖A' 0‖ := norm_add_le _ _
        _ ≤ H*r+e₀ := add_le_add ((hCent x hx).trans
            (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hH)) hZero
        _ = _ := add_comm _ _
    exact_mod_cast hBound
  have hV : closedBall (0:E) v ⊆ closedBall (0:E) r := closedBall_subset_closedBall hvr
  have hSelf : MapsTo N (closedBall (0:E) v) (closedBall (0:E) v) := by
    intro x hx
    have hRadial := norm_taylor_remainder_le_of_centered_derivative_modulus
      A A' hA hAC hCent (hV hx)
    have hA₀ : A 0 = 0 := by simp [A]
    rw [hA₀,sub_zero] at hRadial
    have hX := mem_closedBall_zero_iff.mp hx
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖N x‖ ≤ ‖A x‖+‖B d‖ := norm_add_le _ _
      _ ≤ H/2*‖x‖^2+e₀*‖x‖+‖B d‖ := by
        have hDesc := norm_add_le (A x-A' 0 x) (A' 0 x)
        rw [sub_add_cancel] at hDesc
        exact add_le_add_left (hDesc.trans (add_le_add hRadial
          ((A' 0).le_of_opNorm_le hZero x))) _
      _ ≤ H/2*v^2+e₀*v+‖B d‖ := by
        exact add_le_add_left (add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hX 2) (by positivity))
          (mul_le_mul_of_nonneg_left hX he)) _
      _ = v := by
        have hh : ‖B d‖+H*v^2/2 = (1-e₀)*v := hRad
        linarith only [hh]
  let S := closedBall (0:E) v
  let _ : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  let _ : Nonempty S := ⟨⟨0,mem_closedBall_self hv⟩⟩
  let Nₛ : S → S := hSelf.restrict N S S
  have hContract : ContractingWith q Nₛ := ⟨by exact_mod_cast hq,fun x y =>
    hLipschitz (hV x.prop) (hV y.prop)⟩
  let x := ContractingWith.fixedPoint Nₛ hContract
  have hxEq : N x.val = x.val := congrArg Subtype.val hContract.fixedPoint_isFixedPt.eq
  have hx : Q x.val-Q 0 = d := by
    change x.val-B (Q x.val-Q 0)+B d = x.val at hxEq
    apply B.injective
    have h := add_left_cancel (show x.val+(B d-B (Q x.val-Q 0)) = x.val+0 by
      rw [add_zero]; calc
        _ = x.val-B (Q x.val-Q 0)+B d := by abel
        _ = _ := hxEq)
    exact (sub_eq_zero.mp h).symm
  have hUnique (y : E) (hy : y ∈ closedBall (0:E) r) (hyQ : Q y-Q 0 = d) : y = x.val := by
    have hyEq : N y = y := by unfold N A; rw [hyQ,sub_add_cancel]
    have hh := hLipschitz.dist_le_mul y hy x.val (hV x.prop)
    rw [hyEq,hxEq] at hh
    by_contra hne
    exact (not_le_of_gt (mul_lt_of_lt_one_left (dist_pos.mpr hne) hq)) hh
  have hResidual (y : E) (hy : y ∈ closedBall (0:E) r) :
      ‖y-x.val‖ ≤ ‖B (Q y-Q 0-d)‖/(1-(e₀+H*r)) := by
    have hDifference : y-N y = B (Q y-Q 0-d) := by
      unfold N A
      simp only [map_sub]
      abel
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    have hDist := dist_triangle y (N y) x.val
    have hLip := hLipschitz.dist_le_mul y hy x.val (hV x.prop)
    rw [hxEq] at hLip
    rw [dist_eq_norm y (N y),hDifference] at hDist
    simp only [dist_eq_norm] at hDist hLip
    change ‖N y-x.val‖ ≤ (e₀+H*r)*‖y-x.val‖ at hLip
    linarith only [hDist,hLip]
  let V := fun x => P x-l (Q x)
  let DV := fun x => DP x-l.comp (DQ x)
  have hVD (z : E) (hz : z ∈ closedBall (0:E) r) : HasFDerivAt V (DV z) z :=
    (hP z hz).sub (l.hasFDerivAt.comp z (hQ z hz))
  have hVC : ContinuousOn DV (closedBall (0:E) r) := by dsimp only [DV]; fun_prop
  have hV₀ : DV 0 = 0 := sub_eq_zero.mpr hDual
  have hVM (z : E) (hz : z ∈ closedBall (0:E) r) : ‖DV z-DV 0‖ ≤ M*‖z‖ := by
    rw [hV₀,sub_zero]
    exact hPrice z hz
  have hPriceBound := norm_taylor_remainder_le_of_centered_derivative_modulus V DV hVD hVC hVM (hV x.prop)
  rw [hV₀,zero_apply,sub_zero,Real.norm_eq_abs] at hPriceBound
  have hEq : V x.val-V 0 = P x.val-P 0-l d := by
    dsimp only [V]
    rw [← hx,map_sub]
    ring
  exact ⟨x.val,x.prop,hx,hUnique,hResidual,hEq ▸ hPriceBound⟩

end DufetelleMath.Analysis
