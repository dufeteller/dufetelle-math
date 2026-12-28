/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.StrongLimitInverses
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Taking strong limits through fixed factors and real self-adjoint multipliers. -/

open Filter InnerProductSpace
open scoped Topology RealInnerProductSpace
set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pointwise norm convergence on the space and on its continuous dual. -/
def HasStrongTransposeLimit (A : ℕ → E →L[ℝ] F) (B : E →L[ℝ] F) : Prop :=
  (∀ x, Tendsto (fun n => A n x) atTop (𝓝 (B x))) ∧
  ∀ L : F →L[ℝ] ℝ, Tendsto (fun n => L.comp (A n)) atTop (𝓝 (L.comp B))

/-- Uniformly bounded operators that are Cauchy on each vector have a strong limit. -/
theorem exists_strongLimit_of_cauchySeq [CompleteSpace F] (A : ℕ → E →L[ℝ] F)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖A i‖ ≤ C) (hc : ∀ x, CauchySeq (fun i => A i x)) :
    ∃ B : E →L[ℝ] F, ‖B‖ ≤ C ∧ ∀ x, Tendsto (fun i => A i x) atTop (𝓝 (B x)) := by
  choose b hb using fun x => cauchySeq_tendsto_of_complete (hc x)
  let L : E →ₗ[ℝ] F := {
    toFun := b
    map_add' := fun x y => tendsto_nhds_unique (hb (x+y)) (by
      simp only [map_add]
      exact (hb x).add (hb y))
    map_smul' := fun r x => tendsto_nhds_unique (hb (r • x)) (by
      simp only [map_smul,RingHom.id_apply]
      exact (hb x).const_smul r) }
  have bound (x : E) : ‖L x‖ ≤ C * ‖x‖ := le_of_tendsto (hb x).norm
    (Eventually.of_forall fun i => ((A i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)))
  exact ⟨L.mkContinuous C bound,L.mkContinuous_norm_le hC bound,hb⟩

namespace HasStrongTransposeLimit

variable {A A' : ℕ → E →L[ℝ] F} {B B' : E →L[ℝ] F}

theorem const (S : E →L[ℝ] F) : HasStrongTransposeLimit (fun _ => S) S :=
  ⟨fun _ => tendsto_const_nhds,fun _ => tendsto_const_nhds⟩

theorem add (h : HasStrongTransposeLimit A B) (h' : HasStrongTransposeLimit A' B') :
    HasStrongTransposeLimit (fun n => A n + A' n) (B + B') := by
  refine ⟨fun x => (h.1 x).add (h'.1 x), fun L => ?_⟩
  simp only [ContinuousLinearMap.comp_add]
  exact (h.2 L).add (h'.2 L)

theorem sub (h : HasStrongTransposeLimit A B) (h' : HasStrongTransposeLimit A' B') :
    HasStrongTransposeLimit (fun n => A n - A' n) (B - B') := by
  refine ⟨fun x => (h.1 x).sub (h'.1 x), fun L => ?_⟩
  simp only [ContinuousLinearMap.comp_sub]
  exact (h.2 L).sub (h'.2 L)

theorem postcomp (h : HasStrongTransposeLimit A B) (Q : F →L[ℝ] G) :
    HasStrongTransposeLimit (fun n => Q.comp (A n)) (Q.comp B) :=
  ⟨fun x => (Q.continuous.tendsto _).comp (h.1 x), fun L => h.2 (L.comp Q)⟩

theorem precomp (h : HasStrongTransposeLimit A B) (P : G →L[ℝ] E) :
    HasStrongTransposeLimit (fun n => (A n).comp P) (B.comp P) := by
  refine ⟨fun x => h.1 (P x),fun L => ?_⟩
  have H : Continuous (fun Q : E →L[ℝ] ℝ => Q.comp P) :=
    continuous_id.clm_comp continuous_const
  exact (H.tendsto _).comp (h.2 L)

theorem apply_tendsto (h : HasStrongTransposeLimit A B) {C : ℝ} (hC : ∀ i, ‖A i‖ ≤ C)
    (u : ℕ → E) {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => A i (u i)) atTop (𝓝 (B x)) := by
  have he : Tendsto (fun i => A i (u i) - A i x) atTop (𝓝 0) := by
    simp only [← map_sub]
    refine squeeze_zero_norm (fun i => ((A i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _))) ?_
    simpa only [sub_self,norm_zero,mul_zero] using (hu.sub_const x).norm.const_mul C
  simpa only [sub_add_cancel,zero_add] using he.add (h.1 x)

end HasStrongTransposeLimit

/-- Symmetry passes to a strong limit, and Riesz representation then controls every
transpose test. No uniform convergence of the underlying multipliers is needed. -/
theorem exists_strongTransposeLimit_of_symmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ℕ → H →L[ℝ] H)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖A i‖ ≤ C) (hc : ∀ x, CauchySeq (fun i => A i x))
    (hs : ∀ i x y, ⟪A i x,y⟫_ℝ = ⟪x,A i y⟫_ℝ) :
    ∃ B : H →L[ℝ] H, ‖B‖ ≤ C ∧ HasStrongTransposeLimit A B := by
  obtain ⟨B,hB,hlim⟩ := exists_strongLimit_of_cauchySeq A hC h hc
  refine ⟨B,hB,hlim,?_⟩
  intro L
  let v := (toDual ℝ H).symm L
  have hv (x : H) : ⟪v,x⟫_ℝ = L x := toDual_symm_apply
  have e (i : ℕ) : L.comp (A i) = toDual ℝ H (A i v) := by
    ext x
    exact (hv (A i x)).symm.trans (hs i v x).symm
  have eb : L.comp B = toDual ℝ H (B v) := by
    ext x
    refine tendsto_nhds_unique ((L.continuous.tendsto _).comp (hlim x)) ?_
    have h' := (hlim v).inner (tendsto_const_nhds (x := x)) (𝕜 := ℝ)
    exact h'.congr' (Eventually.of_forall fun i => (hs i v x).trans (hv _))
  simp only [e,eb]
  exact ((toDual ℝ H).continuous.tendsto _).comp (hlim v)

end DufetelleMath.Analysis
