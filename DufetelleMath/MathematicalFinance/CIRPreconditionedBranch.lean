/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPositiveFixedPoint
import DufetelleMath.MathematicalFinance.CIRJointFluxExpansion

/-! Composition with the inverse, and the fixed point in the original flux coordinates. -/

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

private noncomputable def solvedProduct : (A × A) →L[ℝ] X →L[ℝ] X :=
  (ContinuousLinearMap.compL ℝ X Y X T).comp (B.comp J)

private theorem norm_toPair_le (v : A × A) : ‖J v‖ ≤ ‖v‖ :=
  max_le_max (PointwiseBanachAlgebra.norm_val_le v.1) (PointwiseBanachAlgebra.norm_val_le v.2)

private theorem norm_moment_le {M : ℝ} (hp : ‖p‖ ≤ M) :
    ‖P‖ ≤ (D.bound : ℝ)*M := by
  have hm := (norm_nonneg p).trans hp
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg D.bound.coe_nonneg hm) (fun x => ?_)
  change (D.bound : ℝ)*‖p x‖ ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((p.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg x))) D.bound.coe_nonneg

private theorem norm_solvedPure_le {K H : ℝ} (hS : ‖S‖ ≤ K) (hT : ‖T‖ ≤ H) :
    ‖T.comp (S.comp J)‖ ≤ H*K := by
  have hK := (norm_nonneg S).trans hS
  have hJ : ‖S.comp J‖ ≤ K := ContinuousLinearMap.opNorm_le_bound _ hK fun v =>
    (S.le_opNorm (J v)).trans (mul_le_mul hS (norm_toPair_le D v) (norm_nonneg _) hK)
  exact (T.opNorm_comp_le _).trans (mul_le_mul hT hJ (norm_nonneg _) ((norm_nonneg T).trans hT))

private theorem norm_solvedProduct_le {N H : ℝ} (hB : ‖B‖ ≤ N) (hT : ‖T‖ ≤ H) :
    ‖solvedProduct D B T‖ ≤ H*N := by
  have hN := (norm_nonneg B).trans hB
  have hH := (norm_nonneg T).trans hT
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg hH hN) (fun v x => ?_)
  change ‖T (B (J v) x)‖ ≤ _
  have hb := (B.le_opNorm₂ (J v) x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hB (norm_toPair_le D v) (norm_nonneg _) hN) (norm_nonneg _))
  exact (T.le_opNorm _).trans ((mul_le_mul hT hb (norm_nonneg _) hH).trans_eq (by ring))

/-- The state equation in normalized flux coordinates. The price and covariance
increments are the relative multipliers minus one. The subtraction only removes
the derivative in the state. The market contribution remains in the source. -/
def IsCIRSourceFixedPoint (F : Y) (h : A) (x : X) : Prop :=
  ∃ v : A × A, IsCIRPositivePair D P Q h x v ∧
    x = T (F + S (J (v - cirPriceVariation (P x - Q x))) + B (J v) x)

private theorem fixedPoint_iff (F : Y) (h : A) (x : X) :
    IsCIRPositiveFixedPoint D P Q (T.comp (S.comp J)) (solvedProduct D B T) (T F) h x ↔
      IsCIRSourceFixedPoint D p k S B T F h x := by
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  rw [map_add T,map_add T]
  rfl

/-- Uniform local uniqueness in the state space for an arbitrary small center defect. -/
def HasCIRSourceBranch (F : Y) (r d : ℝ) : Prop :=
  ∃ u : A → X, AnalyticOnNhd ℝ u (ball 0 d) ∧ ∀ h ∈ closedBall (0 : A) d,
    u h ∈ closedBall (0 : X) r ∧ IsCIRSourceFixedPoint D p k S B T F h (u h) ∧
      ∀ x ∈ closedBall (0 : X) r, IsCIRSourceFixedPoint D p k S B T F h x → x = u h

theorem hasCIRSourceBranch [CompleteSpace Z] [CompleteSpace X] {M K N H r d δ : ℝ}
    (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (hS : ‖S‖ ≤ K) (hB : ‖B‖ ≤ N) (hT : ‖T‖ ≤ H)
    (hr : IsCIRBranchRadius ((D.bound : ℝ)*M) (H*K) (H*N) r d δ)
    (F : Y) (hf : H*‖F‖ ≤ δ) : HasCIRSourceBranch D p k S B T F r d := by
  have ht := (T.le_opNorm F).trans ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans hf)
  obtain ⟨u,ha,hu⟩ := hasCIRPositiveBranch D P Q (T.comp (S.comp J)) (solvedProduct D B T)
    (norm_moment_le D p hp) (norm_moment_le D k hk)
    (norm_solvedPure_le D S T hS hT) (norm_solvedProduct_le D B T hB hT) hr (T F) ht
  refine ⟨u,ha,fun h hh => ?_⟩
  obtain ⟨hx,he,huniq⟩ := hu h hh
  exact ⟨hx,(fixedPoint_iff D p k S B T F h _).mp he,
    fun x hx' he' => huniq x hx' ((fixedPoint_iff D p k S B T F h _).mpr he')⟩

end DufetelleMath.MathematicalFinance.BanachLSV
