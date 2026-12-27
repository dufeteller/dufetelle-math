/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticDensePivotPropagation
import Foundations.Analysis.GardingFormPerturbation
import Foundations.Analysis.PreconditionedResidualRadii

/-! Stability of the dense-pivot propagator around one invertible reference. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.Analysis

variable {V H D : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)
local notation "G" S => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)
local notation "P" => C(Icc (0 : ℝ) T,H)

omit [CompleteSpace V] in
private theorem ae_norm_bochnerForm_le (b : A) : ∀ᵐ t ∂τ, ‖b t‖ ≤ ‖b‖ := by
  have h : ∀ᵐ t ∂τ, ‖b t‖ₑ ≤ ‖b‖ₑ := by
    rw [Lp.enorm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable b)]
    exact ae_le_eLpNormEssSup
  exact h.mono fun t ht => by
    simpa only [toReal_enorm] using ENNReal.toReal_mono (by simp) ht

omit [CompleteSpace V] [CompleteSpace H] [NormedSpace ℝ D] in
/-- A sufficiently small bounded Bochner change of form preserves half of
the reference energy coercivity with the same pivot term. -/
theorem eventually_garding_bochnerFormClass {κ k : ℝ} (hκ : 0 < κ)
    (S : V →L[ℝ] H) {a : D → A} {d : D} (ha : ContinuousAt a d)
    (hG : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a d t u u+k/2*‖S u‖^2) :
    ∀ᶠ p in 𝓝 d, ∀ᵐ t ∂τ, ∀ u, (κ/2)*‖u‖^2 ≤ a p t u u+k/2*‖S u‖^2 := by
  have hn : ∀ᶠ p in 𝓝 d, ‖a p-a d‖ ≤ κ/2 := by
    have H₀ : ContinuousAt (fun p => ‖a p-a d‖) d := (ha.sub continuousAt_const).norm
    have hd : ‖a d-a d‖ < κ/2 := by simpa only [sub_self,norm_zero] using half_pos hκ
    exact (H₀.eventually (gt_mem_nhds hd)).mono fun _ ht => ht.le
  filter_upwards [hn] with p hp
  filter_upwards [hG,ae_norm_bochnerForm_le (a p-a d),Lp.coeFn_sub (a p) (a d)] with t ht htNorm htSub
  have hB : ‖a p t-a d t‖ ≤ κ/2 := by
    have hb := htNorm.trans hp
    rwa [htSub,Pi.sub_apply] at hb
  have he := garding_of_spatialForm_perturbation S (a d t) (a p t) ht hB
  simpa only [show κ-κ/2 = κ/2 by ring] using he

/-- The invertible reference and its energy bound suffice to construct the
local analytic family of actual dense-pivot terminal propagators. -/
theorem exists_analytic_denseInitialPivotTerminal_of_reference {κ k : ℝ} (hT : 0 ≤ T)
    (hκ : 0 < κ) (hk : 0 ≤ k) (S : V →L[ℝ] H) (hS : DenseRange S)
    {a : D → A} {d : D} (ha : AnalyticAt ℝ a d) (E₀ : (G S) ≃L[ℝ] F)
    (hE₀ : E₀.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) (a d))
    (hG : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a d t u u+k/2*‖S u‖^2) :
    let L : P →L[ℝ] H := ContinuousMap.evalCLM ℝ ⟨T,right_mem_Icc.mpr hT⟩
    ∃ E : D → (G S) ≃L[ℝ] F,
      (∀ᶠ p in 𝓝 d, (E p).toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) (a p) ∧
        ∀ᵐ t ∂τ, ∀ u, (κ/2)*‖u‖^2 ≤ a p t u u+k/2*‖S u‖^2) ∧
      AnalyticAt ℝ (fun p => L.comp (denseInitialPivotTrace hT S (a p) (E p))) d := by
  classical
  intro L
  let J := hilbertPivotMass S
  let E (p : D) : (G S) →L[ℝ] F := zeroTraceEvolutionOfClass J (a p)
  let _ : CompleteSpace (G S) := completeSpace_zeroTraceTimeGraph J 0
  let B : F ≃L[ℝ] (G S) := E₀.symm
  let C := (ContinuousLinearMap.compL ℝ (G S) F (G S)) B.toContinuousLinearMap
  let I := ContinuousLinearMap.id ℝ (G S)
  have he : ContinuousAt E d := (contDiffAt_zeroTraceEvolutionOfClass J (n := 0) ha.contDiffAt).continuousAt
  have hC : C (E d) = I := by
    have eq₀ : E d = E₀.toContinuousLinearMap := hE₀.symm
    exact (congrArg (fun R : (G S) →L[ℝ] F => C R) eq₀).trans
      (ContinuousLinearMap.ext (fun x => E₀.symm_apply_apply x))
  have hc : ContinuousAt (fun p => ‖I-C (E p)‖) d :=
    (continuousAt_const.sub (C.continuous.continuousAt.comp he)).norm
  have hn : ∀ᶠ p in 𝓝 d, ‖I-C (E p)‖ ≤ 1/2 := by
    have h : ‖I-C (E d)‖ < 1/2 := by
      have he := congrArg (fun R : (G S) →L[ℝ] (G S) => ‖I-R‖) hC
      have hz₀ : ‖(0 : (G S) →L[ℝ] (G S))‖ = 0 := ContinuousLinearMap.opNorm_zero
      have hz : ‖I-I‖ = 0 := (congrArg (fun R : (G S) →L[ℝ] (G S) => ‖R‖) (sub_self I)).trans hz₀
      exact he.le.trans_lt (hz.le.trans_lt (by norm_num))
    exact (hc.eventually (gt_mem_nhds h)).mono fun _ h' => h'.le
  have hI : ∀ᶠ p in 𝓝 d, (E p).IsInvertible := hn.mono fun p hp =>
    (isInvertible_and_norm_inverse_le_of_preconditioned_half (E p) B le_rfl hp).1
  let Φ (p : D) : (G S) ≃L[ℝ] F := if h : (E p).IsInvertible then h.choose else E₀
  have hLocal : ∀ᶠ p in 𝓝 d, (Φ p).toContinuousLinearMap = E p ∧
      ∀ᵐ t ∂τ, ∀ u, (κ/2)*‖u‖^2 ≤ a p t u u+k/2*‖S u‖^2 := by
    filter_upwards [hI,eventually_garding_bochnerFormClass hκ S ha.continuousAt hG] with p hp hG'
    refine ⟨?_,hG'⟩
    have he : Φ p = hp.choose := dite_eq_left hp
    exact (congrArg ContinuousLinearEquiv.toContinuousLinearMap he).trans hp.choose_spec
  exact ⟨Φ,hLocal,analyticAt_denseInitialPivotTerminal hT (half_pos hκ) hk S hS Φ ha hLocal⟩

end DufetelleMath.Analysis
