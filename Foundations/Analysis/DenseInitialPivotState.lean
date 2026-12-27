/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DenseInitialPivotTrace

/-! Extending the homogeneous Bochner state to the full initial pivot. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ}

local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)
local notation "G" S => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "P" => C(Icc (0 : ℝ) T,H)

/-- The state of the homogeneous affine solution is a square-integrable
energy trajectory depending linearly on the initial spatial state. -/
noncomputable def homogeneousAffineBochnerState (S : V →L[ℝ] H) (a : A)
    (E : (G S) ≃L[ℝ] F) : V →L[ℝ] U :=
  let C := (Lp.constL (E := V) 2 τ ℝ)
  let L := E.symm.toContinuousLinearMap.comp (-(lpTopOperatorFamily τ 2 a).comp C)
  let Q := (ContinuousLinearMap.fst ℝ U F).comp (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0).subtypeL
  C+Q.comp L

/-- The affine Bochner state has the original energy coordinates shifted
by the constant initial field. -/
theorem homogeneousAffineBochnerState_ae (S : V →L[ℝ] H) (a : A) (E : (G S) ≃L[ℝ] F) (u₀ : V) :
    homogeneousAffineBochnerState S a E u₀ =ᵐ[τ] fun t =>
      u₀+(affineInitialEvolutionCorrection S a E u₀ 0).val.1 t := by
  let g := affineInitialEvolutionCorrection S a E u₀ 0
  let C := Lp.const (E := V) 2 τ u₀
  have he : homogeneousAffineBochnerState S a E u₀ = C+g.val.1 := by
    change C+(E.symm (-(lpTopOperatorFamily τ 2 a C))).val.1 = C+g.val.1
    have hg : E.symm (-(lpTopOperatorFamily τ 2 a C)) = g := by
      change _ = affineInitialEvolutionCorrection S a E u₀ 0
      rw [affineInitialEvolutionCorrection,zero_sub]
      rfl
    rw [hg]
  rw [he]
  filter_upwards [Lp.coeFn_add C g.val.1,Lp.coeFn_const 2 τ u₀] with t ht hc
  change (C+g.val.1 : U) t = _ at ht
  change C t = u₀ at hc
  rw [ht,Pi.add_apply,hc]

/-- The spatial energy of the homogeneous state is bounded linearly by
the norm of the initial datum in the pivot. -/
theorem norm_homogeneousAffineBochnerState_le {κ k : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hk : 0 ≤ k)
    (S : V →L[ℝ] H) (a : A) (E : (G S) ≃L[ℝ] F)
    (hE : E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a)
    (hG : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a t u u+k/2*‖S u‖^2) (u₀ : V) :
    ‖homogeneousAffineBochnerState S a E u₀‖ ≤
      Real.sqrt ((1+k*T*Real.exp (k*T))/κ)*‖S u₀‖ := by
  let g := affineInitialEvolutionCorrection S a E u₀ 0
  have he := (affineInitialEvolutionCorrection_spec hT S a E hE u₀ 0).2.2
  change (∀ᵐ t ∂τ, g.val.2 t + a t (u₀+g.val.1 t) = (0 : F) t) at he
  have hr : ∀ᵐ t ∂τ, g.val.2 t (u₀+g.val.1 t)+κ*‖u₀+g.val.1 t‖^2 ≤
      (0 : F) t (u₀+g.val.1 t)+k/2*‖S (u₀+g.val.1 t)‖^2 := by
    filter_upwards [he,hG] with t ht htG
    let u := u₀+g.val.1 t
    have H := DFunLike.congr_fun ht u
    change g.val.2 t u+(a t u) u = _ at H
    have hg := htG u
    change g.val.2 t u+κ*‖u‖^2 ≤ _
    linarith only [H,hg]
  have h := (affineZeroTracePivot_garding_budget hT hκ hk S u₀ g 0 hr).2
  have hz : (∫ t in Ioc 0 T, ‖(0 : F) t‖^2/(2*κ)) = 0 := by
    calc
      _ = ∫ _ in Ioc (0 : ℝ) T, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero Y 2 τ] with t ht
        change (0 : F) t = 0 at ht
        rw [ht,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div]
      _ = 0 := integral_zero _ _
  rw [hz,add_zero] at h
  have h0 : 0 ≤ (1+k*T*Real.exp (k*T))/κ := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt h0,← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  have hstate := integral_congr_ae ((homogeneousAffineBochnerState_ae S a E u₀).mono
    (fun _ ht => congrArg (fun x : V => ‖x‖^2) ht))
  rw [hstate]
  exact h.trans_eq (by ring)

/-- The homogeneous solution's spatial energy trajectory extends to each
initial state in the dense pivot. -/
noncomputable def denseInitialPivotBochnerState (S : V →L[ℝ] H) (a : A) (E : (G S) ≃L[ℝ] F) :
    H →L[ℝ] U :=
  (homogeneousAffineBochnerState S a E).toLinearMap.extendOfNorm S.toLinearMap

/-- The extended trace and Bochner trajectory still represent the same
physical evolution state. -/
theorem denseInitialPivotBochnerState_spec {κ k : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hk : 0 ≤ k)
    (S : V →L[ℝ] H) (hS : DenseRange S) (a : A) (E : (G S) ≃L[ℝ] F)
    (hE : E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a)
    (hG : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a t u u+k/2*‖S u‖^2) :
    (∀ u, denseInitialPivotBochnerState S a E (S u) = homogeneousAffineBochnerState S a E u) ∧
      ‖denseInitialPivotBochnerState S a E‖ ≤ Real.sqrt ((1+k*T*Real.exp (k*T))/κ) ∧
      ∀ p, (denseInitialPivotTrace hT S a E p,denseInitialPivotBochnerState S a E p) ∈
        timeContinuousImageGraph hT S := by
  let R := denseInitialPivotTrace hT S a E
  let X := denseInitialPivotBochnerState S a E
  have hb : ∀ x, ‖homogeneousAffineBochnerState S a E x‖ ≤ Real.sqrt ((1+k*T*Real.exp (k*T))/κ)*‖S x‖ :=
    norm_homogeneousAffineBochnerState_le hT hκ hk S a E hE hG
  have he (u : V) : X (S u) = homogeneousAffineBochnerState S a E u := LinearMap.extendOfNorm_eq hS ⟨_,hb⟩ u
  have hR := (denseInitialPivotTrace_spec hT hκ hk S hS a E hE hG).1
  refine ⟨he,LinearMap.opNorm_extendOfNorm_le hS (Real.sqrt_nonneg _) hb,?_⟩
  have hc : Continuous (fun p => (R p,X p)) := R.continuous.prodMk X.continuous
  intro p
  have hClosed : IsClosed (timeContinuousImageGraph hT S : Set (P × U)) := by
    unfold timeContinuousImageGraph
    exact ContinuousLinearMap.isClosed_ker _
  refine hS.induction ?_ (hClosed.preimage hc) p
  rintro _ ⟨u,rfl⟩
  change (R (S u), X (S u)) ∈ _
  rw [he,show R (S u) = _ from hR u]
  apply (mem_timeContinuousImageGraph_iff hT S _ _).mpr
  have htr := (affineInitialEvolutionCorrection_spec hT S a E hE u 0).2.1
  filter_upwards [htr,homogeneousAffineBochnerState_ae S a E u] with t ht he'
  change (ContinuousMap.const (Icc (0 : ℝ) T) (S u)+
    zeroTracePivotTrace hT S (affineInitialEvolutionCorrection S a E u 0)) (clampTimeInterval hT t) = _ at ht
  change homogeneousAffineBochnerState S a E u t = _ at he'
  rw [he',← ht,homogeneousAffinePivotTrace_apply]
  rfl

end DufetelleMath.Analysis
