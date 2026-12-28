/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedResidual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Effective inversion and a dual Taylor remainder for a map
with a controlled derivative. -/

open Real Set Filter Metric MeasureTheory
open scoped Topology NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A derivative with a centered linear modulus gives the exact
quadratic Taylor factor one half on every radius of the ball. -/
theorem norm_taylor_remainder_le_of_centered_derivative_modulus
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Q : E → F) (DQ : E → E →L[ℝ] F) {r H : ℝ}
    (hD : ∀ x ∈ closedBall (0:E) r, HasFDerivAt Q (DQ x) x)
    (hC : ContinuousOn DQ (closedBall (0:E) r))
    (hMod : ∀ x ∈ closedBall (0:E) r, ‖DQ x-DQ 0‖ ≤ H*‖x‖)
    {x : E} (hx : x ∈ closedBall (0:E) r) :
    ‖Q x-Q 0-DQ 0 x‖ ≤ H/2*‖x‖^2 := by
  let f := fun t : ℝ => Q (t • x)-Q 0-t • DQ 0 x
  let g := fun t : ℝ => (DQ (t • x)-DQ 0) x
  have hMap (t : ℝ) (ht : t ∈ Icc 0 1) : t • x ∈ closedBall (0:E) r := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (mem_closedBall_zero_iff.mp hx)
  have hSM : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have hDOn : ContinuousOn (fun t : ℝ => DQ (t • x)) (Icc 0 1) :=
    hC.comp hSM.continuousOn hMap
  have hG : ContinuousOn g (Icc (0:ℝ) 1) := (hDOn.sub continuousOn_const).clm_apply continuousOn_const
  have hFd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt f (g t) t := by
    have h1 := (hD (t • x) (hMap t ht)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
    have h2 := (hasDerivAt_id t).smul_const (DQ 0 x)
    have hh := (h1.sub_const (Q 0)).sub h2
    change HasDerivAt f ((DQ (t • x)) (1 • x)-(1:ℝ) • DQ 0 x) t at hh
    simpa only [g,one_smul,sub_apply] using hh
  have hI : IntervalIntegrable g volume 0 1 := hG.intervalIntegrable_of_Icc zero_le_one
  have hEq : (∫ t in (0:ℝ)..1, g t) = Q x-Q 0-DQ 0 x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hFd t (by simpa only [uIcc_of_le zero_le_one] using ht)) hI]
    simp [f]
  have hSmall (t : ℝ) (ht : t ∈ Icc 0 1) : ‖g t‖ ≤ H*‖x‖^2*t := by
    calc
      _ ≤ ‖DQ (t • x)-DQ 0‖*‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (H*‖t • x‖)*‖x‖ := mul_le_mul_of_nonneg_right (hMod _ (hMap t ht)) (norm_nonneg _)
      _ = _ := by rw [norm_smul,Real.norm_of_nonneg ht.1]; ring
  calc
    _ = ‖∫ t in (0:ℝ)..1, g t‖ := by rw [hEq]
    _ ≤ ∫ t in (0:ℝ)..1, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0:ℝ)..1, H*‖x‖^2*t :=
      intervalIntegral.integral_mono_on zero_le_one hI.norm
        ((continuous_const.mul continuous_id).intervalIntegrable _ _) hSmall
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_id]; norm_num; ring

/-- The local solution of the finite smile equations with an explicit
inverse-radius bound, and the dual quadratic price error under
centered Taylor estimates for the quote and payoff maps. -/
theorem exists_finite_smile_calibration_with_dual_remainder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Q : E → F) (DQ : E → E →L[ℝ] F) (J : E ≃L[ℝ] F)
    (P : E → ℝ) (DP : E →L[ℝ] ℝ) {L Hq Hp r : ℝ} (hL : 0 < L)
    (hHq : 0 ≤ Hq) (hHp : 0 ≤ Hp) (hr : 0 ≤ r)
    (hJ : DQ 0 = (J : E →L[ℝ] F)) (hInv : ‖(J.symm : F →L[ℝ] E)‖ ≤ L)
    (hD : ∀ x ∈ closedBall (0:E) r, HasFDerivAt Q (DQ x) x)
    (hC : ContinuousOn DQ (closedBall (0:E) r))
    (hMod : ∀ x ∈ closedBall (0:E) r, ‖DQ x-DQ 0‖ ≤ Hq*‖x‖)
    (hSmall : L*Hq*r ≤ 1/2)
    (hP : ∀ x ∈ closedBall (0:E) r, |P x-P 0-DP x| ≤ Hp/2*‖x‖^2)
    {d : F} (hd : ‖d‖ ≤ r/(2*L)) :
    ∃ θ ∈ closedBall (0:E) r, Q θ-Q 0 = d ∧
      (∀ ψ ∈ closedBall (0:E) r, Q ψ-Q 0 = d → ψ = θ) ∧
      ‖θ‖ ≤ 2*L*‖d‖ ∧
      ∃ dual : F →L[ℝ] ℝ, dual.comp (J : E →L[ℝ] F) = DP ∧
        |P θ-P 0-dual d| ≤ (Hp+‖dual‖*Hq)/2*(2*L)^2*‖d‖^2 := by
  let G := fun θ => Q θ-Q 0-d
  let Jinv := (J.symm : F →L[ℝ] E)
  have hDG (x : E) (hx : x ∈ closedBall (0:E) r) :
      HasFDerivWithinAt G (DQ x) (closedBall (0:E) r) x :=
    (((hD x hx).sub_const (Q 0)).sub_const d).hasFDerivWithinAt
  have hOne : Jinv.comp (J : E →L[ℝ] F) = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro x
    exact J.symm_apply_apply x
  have hPre (x : E) (hx : x ∈ closedBall (0:E) r) :
      ‖ContinuousLinearMap.id ℝ E-Jinv.comp (DQ x)‖ ≤ ((1/2:ℝ≥0):ℝ) := by
    rw [← hOne,← ContinuousLinearMap.comp_sub]
    have hDx : ‖(J : E →L[ℝ] F)-DQ x‖ ≤ Hq*r := by
      rw [← hJ, norm_sub_rev]
      exact (hMod x hx).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hHq)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul hInv hDx (norm_nonneg _) hL.le).trans (by simpa only [mul_assoc,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hSmall)
  have hRes : ‖J.symm (G 0)‖ ≤ (1-((1/2:ℝ≥0):ℝ))*r := by
    change ‖Jinv (G 0)‖ ≤ _
    rw [show G 0 = -d from by simp [G],map_neg,norm_neg]
    have h := (ContinuousLinearMap.le_opNorm Jinv d).trans
      (mul_le_mul_of_nonneg_right hInv (norm_nonneg d))
    have h' := (le_div_iff₀ (show 0 < 2*L by positivity)).1 hd
    norm_num at ⊢
    linarith only [h,h']
  obtain ⟨θ,hθ,hZero,hResidual⟩ :=
    exists_zero_of_preconditioned_residual G DQ J.symm 0 hr (q := (1/2:ℝ≥0))
      (by norm_num) hDG hPre hRes
  have hQ : Q θ-Q 0 = d := sub_eq_zero.mp hZero
  have hUniq (ψ : E) (hψ : ψ ∈ closedBall (0:E) r) (hψQ : Q ψ-Q 0 = d) : ψ = θ := by
    have h := hResidual ψ hψ
    change ‖ψ-θ‖ ≤ _ at h
    rw [show G ψ = 0 from sub_eq_zero.mpr hψQ,map_zero,norm_zero,zero_div] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hθBound : ‖θ‖ ≤ 2*L*‖d‖ := by
    have h := hResidual 0 (mem_closedBall_self hr)
    rw [zero_sub,norm_neg,show G 0 = -d from by simp [G],map_neg,norm_neg] at h
    have h' := (ContinuousLinearMap.le_opNorm Jinv d).trans
      (mul_le_mul_of_nonneg_right hInv (norm_nonneg d))
    norm_num at h
    change ‖J.symm d‖ ≤ L*‖d‖ at h'
    linarith only [h,h']
  let dual := DP.comp Jinv
  have hTrans : dual.comp (J : E →L[ℝ] F) = DP := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg DP (J.symm_apply_apply x)
  refine ⟨θ,hθ,hQ,hUniq,hθBound,dual,hTrans,?_⟩
  let R := Q θ-Q 0-J θ
  have hR : ‖R‖ ≤ Hq/2*‖θ‖^2 := by
    change ‖Q θ-Q 0-(J : E →L[ℝ] F) θ‖ ≤ _
    rw [← hJ]
    exact norm_taylor_remainder_le_of_centered_derivative_modulus Q DQ hD hC hMod hθ
  have hIdentity : P θ-P 0-dual d = (P θ-P 0-DP θ)-dual R := by
    change P θ-P 0-dual d = (P θ-P 0-DP θ)-dual (Q θ-Q 0-J θ)
    rw [hQ,map_sub,show dual (J θ) = DP θ from congrArg (fun f : E →L[ℝ] ℝ => f θ) hTrans]
    ring
  rw [hIdentity]
  refine (abs_sub _ _).trans ?_
  rw [← Real.norm_eq_abs (dual R)]
  calc
    _ ≤ Hp/2*‖θ‖^2+‖dual‖*(Hq/2*‖θ‖^2) :=
      add_le_add (hP θ hθ) ((ContinuousLinearMap.le_opNorm dual R).trans
        (mul_le_mul_of_nonneg_left hR (norm_nonneg _)))
    _ = (Hp+‖dual‖*Hq)/2*‖θ‖^2 := by ring
    _ ≤ (Hp+‖dual‖*Hq)/2*(2*L*‖d‖)^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hθBound _) (by positivity)
    _ = _ := by ring

end DufetelleMath.Analysis
