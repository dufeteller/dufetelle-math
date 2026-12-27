/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotAction
import Foundations.Analysis.OperatorContinuation
import Foundations.Analysis.RieszPivotReference

/-! Solvability by continuation from the Riesz form for spatial actions. -/

open TopologicalSpace Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

/-- Continuation for an affine spatial perturbation, exposing the
uniform norm bound on the segment to the estimate for the graph. -/
theorem isInvertible_of_affine_action {X W Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (D : X →L[ℝ] Z) (Q : X →L[ℝ] W) (L₀ L : W →L[ℝ] Z)
    (hi : (D + L₀.comp Q).IsInvertible) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ R : W →L[ℝ] Z, R = (1-t) • L₀ + t • L →
      ‖R‖ ≤ ‖L₀‖ + ‖L‖ → ∀ x, ‖x‖ ≤ C * ‖(D + R.comp Q) x‖) :
    (D + L.comp Q).IsInvertible := by
  let R := fun t : ℝ => (1-t) • L₀ + t • L
  have hR : Continuous R := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have he : R 0 = L₀ := by simp [R]
  have hf : R 1 = L := by simp [R]
  rw [← hf]
  refine isInvertible_of_uniform_path_bound (fun t => D + (R t).comp Q)
    (continuous_const.add (hR.clm_comp continuous_const)) ?_ hc ?_
  · rw [he]
    exact hi
  intro t ht
  refine hb t ht (R t) rfl ?_
  refine (norm_add_le ((1-t) • L₀) (t • L)).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "B" => (U →L[ℝ] F)
local notation "G[" S "]" => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)
local notation "P" => C(Icc (0 : ℝ) T,H)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)

theorem IsPivotActionGarding.convex {S : V →L[ℝ] H} {L₀ L : B} {κ k t : ℝ}
    (h₀ : IsPivotActionGarding S L₀ κ k) (h : IsPivotActionGarding S L κ k)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsPivotActionGarding S ((1-t) • L₀ + t • L) κ k := by
  intro u
  have he : ((1-t) • L₀ + t • L) u = (1-t) • L₀ u + t • L u := rfl
  rw [he]
  filter_upwards [h₀ u,h u,Lp.coeFn_add ((1-t) • L₀ u) (t • L u),Lp.coeFn_smul (1-t) (L₀ u),
    Lp.coeFn_smul t (L u)] with s hu hv hsum he₀ he₁
  rw [hsum,Pi.add_apply,he₀,he₁,Pi.smul_apply,Pi.smul_apply,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hv ht.1]

variable [CompleteSpace V] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Invertibility for a Gårding action follows from invertibility at a
single reference with a common lower bound along the segment. -/
theorem isInvertible_pivotActionEvolution_of_reference (S : V →L[ℝ] H)
    (L₀ L : B) {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (h₀ : IsPivotActionGarding S L₀ κ k) (h : IsPivotActionGarding S L κ k)
    (hi : (pivotActionEvolution S L₀).IsInvertible) :
    (pivotActionEvolution S L).IsInvertible := by
  let _ : CompleteSpace G[S] := completeSpace_zeroTraceTimeGraph (hilbertPivotMass S) 0
  let M := ‖L₀‖ + ‖L‖
  let c := Real.exp (k*T)/κ
  have hn : 0 ≤ max c (1+M*c) := le_max_of_le_left (div_nonneg (Real.exp_pos _).le hκ.le)
  let W := zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0
  refine isInvertible_of_affine_action ((ContinuousLinearMap.snd ℝ U F).comp W.subtypeL)
    ((ContinuousLinearMap.fst ℝ U F).comp W.subtypeL) L₀ L hi hn ?_
  intro t ht R hR hM
  subst R
  exact norm_pivotActionEvolution_graph_le S _ hκ hk (h₀.convex h ht) hM

/-- No uniform-norm continuity of the coefficients is required. -/
theorem isInvertible_pivotActionEvolution [SeparableSpace V] (hT : 0 ≤ T)
    (S : V →L[ℝ] H) (hS : Function.Injective S)
    (L : B) {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k) (h : IsPivotActionGarding S L κ k) :
    (pivotActionEvolution S L).IsInvertible := by
  obtain ⟨a,E,hE,ha⟩ := exists_rieszPivotReference hT S hS
  refine isInvertible_pivotActionEvolution_of_reference S (lpTopOperatorFamily τ 2 a) L
    (lt_min one_pos hκ) hk (isPivotActionGarding_of_class S a ?_) ?_ ⟨E,hE⟩
  · refine ha.mono fun s hs v => ?_
    rw [hs]
    refine le_trans (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)) ?_
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hk zero_le_two) (sq_nonneg _))
  · intro u
    exact (h u).mono fun s hs => (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hs

end DufetelleMath.Analysis
