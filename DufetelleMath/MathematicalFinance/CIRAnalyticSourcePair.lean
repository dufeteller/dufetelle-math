/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPreconditionedBranch
import DufetelleMath.MathematicalFinance.CIRSmallIncrement

/-! Recover the analytic auxiliary fields of the preconditioned branch. -/

open Metric
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {X Z Y Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : PointwiseBanachAlgebraData Z Ω) (p k : X →L[ℝ] Z)
    (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y) (T : Y →L[ℝ] X)

local notation "A" => PointwiseBanachAlgebra D
local notation "P" => (PointwiseBanachAlgebra.ofBaseCLM D).comp p
local notation "Q" => (PointwiseBanachAlgebra.ofBaseCLM D).comp k
local notation "J" => (PointwiseBanachAlgebra.toBaseCLM D).prodMap (PointwiseBanachAlgebra.toBaseCLM D)

variable [CompleteSpace Z] [CompleteSpace X]
  {M K N H r d δ : ℝ}

/-- The same quadratic construction that produces the state also
produces analytic relative increments on the entire open market ball.
They agree with every admissible positive pair over any state in the
ball solving the preconditioned equation. -/
theorem exists_analytic_cirSourcePair (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M)
    (hS : ‖S‖ ≤ K) (hB : ‖B‖ ≤ N) (hT : ‖T‖ ≤ H)
    (hr : IsCIRBranchRadius ((D.bound : ℝ)*M) (H*K) (H*N) r d δ)
    (F : Y) (hf : ‖T F‖ ≤ δ) (hs : HasCIRSourceBranch D p k S B T F r d) :
    ∃ v : A → Z × Z, AnalyticOnNhd ℝ v (ball 0 d) ∧
      ∀ h ∈ closedBall (0 : A) d, ∀ x ∈ closedBall (0 : X) r,
        IsCIRSourceFixedPoint D p k S B T F h x →
        ∀ z, IsCIRPositivePair D P Q h x z → J z = v h := by
  let L := T.comp (S.comp J)
  let U := (ContinuousLinearMap.compL ℝ X Y X T).comp (B.comp J)
  have hj : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
    (norm_cirIncrement_toBase_le D z).trans_eq (one_mul _).symm
  have hbase : ‖PointwiseBanachAlgebra.ofBaseCLM D‖ ≤ (D.bound : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound _ D.bound.coe_nonneg fun _ => le_rfl
  have hp' := (ContinuousLinearMap.opNorm_comp_le (PointwiseBanachAlgebra.ofBaseCLM D) p).trans
    (mul_le_mul hbase hp (norm_nonneg _) D.bound.coe_nonneg)
  have hk' := (ContinuousLinearMap.opNorm_comp_le (PointwiseBanachAlgebra.ofBaseCLM D) k).trans
    (mul_le_mul hbase hk (norm_nonneg _) D.bound.coe_nonneg)
  have hH := (norm_nonneg T).trans hT
  have hL : ‖L‖ ≤ H*K := by
    have h := (S.opNorm_comp_le J).trans (mul_le_of_le_one_right (norm_nonneg _) hj)
    exact (T.opNorm_comp_le _).trans (mul_le_mul hT (h.trans hS) (norm_nonneg _) hH)
  have hU : ‖U‖ ≤ H*N := by
    refine U.opNorm_le_bound (mul_nonneg hH ((norm_nonneg B).trans hB)) fun z => ?_
    have hu := (B.le_opNorm (J z)).trans
      (mul_le_mul hB (norm_cirIncrement_toBase_le D z) (norm_nonneg _) ((norm_nonneg B).trans hB))
    exact (T.opNorm_comp_le _).trans ((mul_le_mul hT hu (norm_nonneg _) hH).trans_eq
      (mul_assoc _ _ _).symm)
  obtain ⟨u,ha,hu⟩ := exists_analytic_cirQuadraticSolution P Q L U hp' hk' hL hU hr.1 (T F) hf
  let V := (J).comp (ContinuousLinearMap.snd ℝ X (A × A))
  refine ⟨V ∘ u,fun h hh => (V.analyticAt _).comp (ha h hh),?_⟩
  intro h hh x hx he z hz
  have hq := hu h hh
  have hv := IsCIRQuadraticSolution.positivePair D P Q L U hp' hk' hr.1 hh hq.1 hq.2.1
  have hx' : (u h).1 ∈ closedBall (0 : X) r :=
    mem_closedBall_zero_iff.mpr ((norm_fst_le _).trans (mem_closedBall_zero_iff.mp hq.1))
  have hsol : IsCIRSourceFixedPoint D p k S B T F h (u h).1 := by
    refine ⟨(u h).2,hv,?_⟩
    rw [map_add T,map_add T]
    exact hq.2.1.1
  have uniq := (hs.choose_spec.2 h hh).2.2
  have eq := (uniq x hx he).trans (uniq _ hx' hsol).symm
  have hz' : IsCIRPositivePair D P Q h (u h).1 z := eq ▸ hz
  exact congrArg J (IsCIRPositivePair.unique D P Q hz' hv)

end DufetelleMath.MathematicalFinance.BanachLSV
