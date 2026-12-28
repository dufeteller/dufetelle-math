/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPreconditionedBranch

/-! Uniform smallness of the relative quotient and square-root increments. -/

open Metric

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {M K N r d δ ε a : ℝ}

/-- A common radius in the market and state variables, chosen from the
moment budget alone, independently of the feedback operators. -/
def IsCIRSmallIncrementRadius (M ε a : ℝ) : Prop :=
  ∃ r d δ, IsCIRQuadraticRadius M 0 0 r d δ ∧ a ≤ d ∧ a ≤ δ ∧ r < ε

theorem exists_cirSmallIncrementRadius (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ IsCIRSmallIncrementRadius M ε a := by
  obtain ⟨r,d,δ,hr,he⟩ := exists_cirQuadraticRadius hM le_rfl le_rfl (half_pos hε)
  exact ⟨min d δ,lt_min hr.market_pos hr.forcing_pos,r,d,δ,hr,min_le_left _ _,min_le_right _ _,
    he.trans_lt (half_lt_self hε)⟩

/-- State radius sufficient for strict smallness of both increments on
the existing branch. It involves no horizon or norm of the algebra unit. -/
noncomputable def cirIncrementRadius (M ε : ℝ) := ε / (14 * max 1 M)

theorem cirIncrementRadius_pos (M : ℝ) (hε : 0 < ε) : 0 < cirIncrementRadius M ε := by
  unfold cirIncrementRadius
  positivity

theorem cirIncrementRadius_lt (hr : r ≤ cirIncrementRadius M ε) (hε : 0 < ε) :
    7 * max 1 M * r < ε := by
  have h : r * (14 * max 1 M) ≤ ε := (le_div_iff₀ (by positivity : 0 < 14 * max 1 M)).mp hr
  linarith only [h,hε]

variable {X Z Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : PointwiseBanachAlgebraData Z Ω)
local notation "A" => PointwiseBanachAlgebra D
local notation "J" => (PointwiseBanachAlgebra.toBaseCLM D).prodMap (PointwiseBanachAlgebra.toBaseCLM D)

section Algebra

variable [CompleteSpace Z] [CompleteSpace X] (p k : X →L[ℝ] (PointwiseBanachAlgebra D))
  {h : PointwiseBanachAlgebra D} {x : X} {v : PointwiseBanachAlgebra D × PointwiseBanachAlgebra D}

theorem IsCIRPositivePair.norm_lt_of_small (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M)
    (ha : IsCIRSmallIncrementRadius M ε a) (hh : ‖h‖ ≤ a) (hx : ‖x‖ ≤ a)
    (hv : IsCIRPositivePair D p k h x v) : ‖v‖ < ε := by
  obtain ⟨r,d,δ,hr,hd,hδ,he⟩ := ha
  have hb := IsCIRPositivePair.norm_le D p k hp hk le_rfl le_rfl hr
    (mem_closedBall_zero_iff.mpr (hh.trans hd)) (hx.trans hδ) hv
  exact ((norm_snd_le (x,v)).trans hb).trans_lt he

/-- The outer branch radius controls the root without an a priori bound
on it. The two polynomial equations then give a bound linear in the data. -/
theorem IsCIRPositivePair.norm_le_of_branch (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M)
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hr : IsCIRBranchRadius M K N r d δ)
    (hh : ‖h‖ ≤ d) (hx : ‖x‖ ≤ r) (hv : IsCIRPositivePair D p k h x v) :
    ‖v‖ ≤ 7 * max 1 M * r := by
  obtain ⟨hi,R,d',δ',ho,hδ,_,hd,_⟩ := hr
  have hb := IsCIRPositivePair.norm_le D p k hp hk hK hN ho
    (mem_closedBall_zero_iff.mpr (hh.trans hd)) (hx.trans hδ) hv
  have hw : ‖v.2‖ ≤ 1/2 :=
    ((norm_snd_le v).trans (norm_snd_le (x,v))).trans (hb.trans ho.half)
  have hkx : ‖k x‖ ≤ M*r := (k.le_opNorm x).trans
    (mul_le_mul hk hx (norm_nonneg _) ((norm_nonneg k).trans hk))
  have hpx : ‖p x‖ ≤ M*r := (p.le_opNorm x).trans
    (mul_le_mul hp hx (norm_nonneg _) ((norm_nonneg p).trans hp))
  obtain ⟨ez,ew⟩ := uniformScalarRoots_of_eval D hv
  have hhr := hh.trans hi.market_le
  have he := uniformScalarRoots_max_le (hhr.trans hi.half) (hkx.trans hi.moments) hw ez ew
  have hmr := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) M) hi.state_pos.le
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left
    (max_le (hhr.trans (le_mul_of_one_le_left hi.state_pos.le (le_max_left _ _)))
      ((max_le hpx hkx).trans hmr)) (by norm_num))

end Algebra

variable (p k : X →L[ℝ] Z)
local notation "P" => (PointwiseBanachAlgebra.ofBaseCLM D).comp p
local notation "Q" => (PointwiseBanachAlgebra.ofBaseCLM D).comp k

private theorem rescaledMoment_le (hp : ‖p‖ ≤ M) : ‖P‖ ≤ (D.bound : ℝ)*M := by
  have hm := (norm_nonneg p).trans hp
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg D.bound.coe_nonneg hm) (fun x => ?_)
  change (D.bound : ℝ)*‖p x‖ ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((p.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg x))) D.bound.coe_nonneg

theorem norm_cirIncrement_toBase_le (v : A × A) : ‖J v‖ ≤ ‖v‖ :=
  max_le_max (PointwiseBanachAlgebra.norm_val_le v.1) (PointwiseBanachAlgebra.norm_val_le v.2)

variable [CompleteSpace Z] [CompleteSpace X] {h : PointwiseBanachAlgebra D} {x : X} {v : PointwiseBanachAlgebra D × PointwiseBanachAlgebra D}
  {K₀ K₁ : ℝ}

local notation "L" => (D.bound : ℝ) * max K₀ K₁

/-- The unscaled scalar jets are small on a neighborhood that depends only
on the common rescaled moment budget and the requested tolerance. -/
theorem IsCIRPositivePair.norm_base_lt_of_small (hp : ‖p‖ ≤ K₀) (hk : ‖k‖ ≤ K₁)
    (ha : IsCIRSmallIncrementRadius L ε a) (hh : ‖h‖ ≤ a) (hx : ‖x‖ ≤ a)
    (hv : IsCIRPositivePair D P Q h x v) : ‖J v‖ < ε :=
  (norm_cirIncrement_toBase_le D v).trans_lt (IsCIRPositivePair.norm_lt_of_small D P Q
    (rescaledMoment_le D p (hp.trans (le_max_left K₀ K₁)))
    (rescaledMoment_le D k (hk.trans (le_max_right K₀ K₁))) ha hh hx hv)

/-- On the full existing branch the two base norms are small as soon as the
state radius lies below the prescribed budget. -/
theorem IsCIRPositivePair.norm_base_lt_of_branch (hp : ‖p‖ ≤ K₀) (hk : ‖k‖ ≤ K₁)
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hr : IsCIRBranchRadius L K N r d δ)
    (he : r ≤ cirIncrementRadius L ε) (hε : 0 < ε)
    (hh : ‖h‖ ≤ d) (hx : ‖x‖ ≤ r) (hv : IsCIRPositivePair D P Q h x v) : ‖J v‖ < ε :=
  (norm_cirIncrement_toBase_le D v).trans_lt
    ((IsCIRPositivePair.norm_le_of_branch D P Q
      (rescaledMoment_le D p (hp.trans (le_max_left K₀ K₁)))
      (rescaledMoment_le D k (hk.trans (le_max_right K₀ K₁))) hK hN hr hh hx hv).trans_lt
      (cirIncrementRadius_lt he hε))

end DufetelleMath.MathematicalFinance.BanachLSV
