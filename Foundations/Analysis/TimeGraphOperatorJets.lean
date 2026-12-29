/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeOperatorJetAlgebra
import Foundations.Analysis.TimePrimitiveLp

/-! Lifting uniform orbit estimates to zero trace graphs without estimating the time derivative of a translated state. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

variable {ι : Type*} {X Y Z : ι → Type}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
  {n : ℕ} {μ : ι → Measure ℝ}

variable [∀ i, IsFiniteMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] (J : ∀ i, X i →L[ℝ] Y i)

local notation "G[" i "]" => (zeroTraceTimeGraph (μ := μ i) (J i) 0 : Type)
local notation "U[" i "]" => (Lp (X i) 2 (μ i) : Type)
local notation "V[" i "]" => (Lp (Y i) 2 (μ i) : Type)
local notation "W[" i "]" => (Lp (Z i) 2 (μ i) : Type)

theorem exists_uniformTimeGraphAction {A : ∀ i, ℝ → ℝ → X i →L[ℝ] Z i}
    (h : HasTimeOperatorJets μ n A) :
    ∃ B : ∀ i, ℝ → G[i] →L[ℝ] W[i], HasUniformRealJets n B ∧
      ∀ i h u, B i h u =ᵐ[μ i] fun t => A i h t (u.val.1 t) := by
  let P (i : ι) : G[i] →L[ℝ] U[i] :=
    (ContinuousLinearMap.fst ℝ (U[i]) (V[i])).comp (zeroTraceTimeGraph (μ := μ i) (J i) 0).subtypeL
  have hp (i : ι) : ‖P i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [one_mul]
    exact norm_fst_le u.val
  obtain ⟨M,hM,e⟩ := h
  have hP := hasUniformRealJets_const n P zero_le_one hp
  exact ⟨_,HasUniformRealJets.comp hM hP,fun i h u => e i h u.val.1⟩

theorem exists_uniformTimeGraphEvolution (A : ∀ i, ℝ → ℝ → X i →L[ℝ] Y i)
    (E : ∀ i, G[i] →L[ℝ] V[i])
    (he : ∀ i u, E i u =ᵐ[μ i] fun t => u.val.2 t + A i 0 t (u.val.1 t))
    (h : HasTimeOperatorJets μ n (fun i s t => A i s t - A i 0 t)) :
    ∃ B : ∀ i, ℝ → G[i] →L[ℝ] V[i], HasUniformRealJets n (fun i s => B i s - B i 0) ∧
      ∀ i s u, B i s u =ᵐ[μ i] fun t => u.val.2 t + A i s t (u.val.1 t) := by
  obtain ⟨M,hM,e⟩ := exists_uniformTimeGraphAction J h
  let B := fun i s => E i + M i s
  refine ⟨B,?_,?_⟩
  · have eq : (fun i s => B i s - B i 0) = (fun i s => M i s - M i 0) :=
      funext fun i => funext fun h => add_sub_add_left_eq_sub (M i h) (M i 0) (E i)
    rw [eq]
    exact hM.sub (HasUniformRealJets.freeze hM)
  · intro i s u
    filter_upwards [he i u,e i s u,Lp.coeFn_add (E i u) (M i s u)] with t h₁ h₂ h₃
    change (E i u + M i s u : V[i]) t = _
    rw [h₃,Pi.add_apply,h₁,h₂,sub_apply]
    abel

end DufetelleMath.Analysis
