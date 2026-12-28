/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AffineInitialEvolution
import Foundations.Analysis.AffineTimeGraphPivotBudget
import Mathlib.Analysis.Normed.Operator.Extend

/-! Extending the homogeneous evolution trace to a dense Hilbert pivot. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ}

local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)
local notation "G" S => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)
local notation "P" => C(Icc (0 : ℝ) T,H)

/-- The trace of the homogeneous affine solution is linear in its initial
energy-domain state. -/
noncomputable def homogeneousAffinePivotTrace (hT : 0 ≤ T) (S : V →L[ℝ] H) (a : A)
    (E : (G S) ≃L[ℝ] F) : V →ₗ[ℝ] P :=
  let C := (Lp.constL (E := V) 2 τ ℝ)
  let L := E.symm.toContinuousLinearMap.comp (-(lpTopOperatorFamily τ 2 a).comp C)
  let I : H →ₗ[ℝ] P :=
    { toFun := ContinuousMap.const (Icc (0 : ℝ) T)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  I.comp S.toLinearMap + ((zeroTracePivotTrace hT S).comp L).toLinearMap

theorem homogeneousAffinePivotTrace_apply (hT : 0 ≤ T) (S : V →L[ℝ] H) (a : A)
    (E : (G S) ≃L[ℝ] F) (u₀ : V) :
    homogeneousAffinePivotTrace hT S a E u₀ =
      affineZeroTracePivot hT S u₀ (affineInitialEvolutionCorrection S a E u₀ 0) := by
  change ContinuousMap.const (Icc (0 : ℝ) T) (S u₀)+
    zeroTracePivotTrace hT S (E.symm (-(lpTopOperatorFamily τ 2 a (Lp.const 2 τ u₀)))) = _
  rw [affineZeroTracePivot,affineInitialEvolutionCorrection,zero_sub]
  rfl

/-- Gårding controls the homogeneous energy-domain trace by the initial
pivot norm, with a bound independent of the initial spatial energy. -/
theorem norm_homogeneousAffinePivotTrace_le {κ k : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hk : 0 ≤ k)
    (S : V →L[ℝ] H) (a : A) (E : (G S) ≃L[ℝ] F)
    (hE : E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a)
    (hG : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a t u u+k/2*‖S u‖^2) (u₀ : V) :
    ‖homogeneousAffinePivotTrace hT S a E u₀‖ ≤ Real.sqrt (Real.exp (k*T))*‖S u₀‖ := by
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
  have h := (affineZeroTracePivot_garding_budget hT hκ hk S u₀ g 0 hr).1
  have hz : (∫ t in Ioc 0 T, ‖(0 : F) t‖^2/(2*κ)) = 0 := by
    have hzero := Lp.coeFn_zero Y 2 τ
    calc
      _ = ∫ _ in Ioc (0 : ℝ) T, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hzero] with t ht
        change (0 : F) t = 0 at ht
        rw [ht,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div]
      _ = 0 := integral_zero _ _
  rw [hz,add_zero] at h
  rw [homogeneousAffinePivotTrace_apply]
  change ‖affineZeroTracePivot hT S u₀ g‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Real.exp_nonneg _)]
  exact h.trans_eq (by ring)

/-- Extend the homogeneous solution trace from the energy domain to every
initial point of the Hilbert pivot. -/
noncomputable def denseInitialPivotTrace (hT : 0 ≤ T) (S : V →L[ℝ] H) (a : A)
    (E : (G S) ≃L[ℝ] F) : H →L[ℝ] P :=
  (homogeneousAffinePivotTrace hT S a E).extendOfNorm S.toLinearMap

/-- The extension preserves the trace construction and its quantitative
operator bound under density of the spatial pivot. -/
theorem denseInitialPivotTrace_spec {κ k : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hk : 0 ≤ k)
    (S : V →L[ℝ] H) (hS : DenseRange S) (a : A) (E : (G S) ≃L[ℝ] F)
    (hE : E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a)
    (hG : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a t u u+k/2*‖S u‖^2) :
    (∀ u, denseInitialPivotTrace hT S a E (S u) = homogeneousAffinePivotTrace hT S a E u) ∧
      ‖denseInitialPivotTrace hT S a E‖ ≤ Real.sqrt (Real.exp (k*T)) ∧
      ∀ p, denseInitialPivotTrace hT S a E p ⟨0,left_mem_Icc.mpr hT⟩ = p := by
  have hb : ∀ x, ‖homogeneousAffinePivotTrace hT S a E x‖ ≤ Real.sqrt (Real.exp (k*T))*‖S x‖ :=
    norm_homogeneousAffinePivotTrace_le hT hκ hk S a E hE hG
  have he (u : V) : denseInitialPivotTrace hT S a E (S u) = homogeneousAffinePivotTrace hT S a E u :=
    LinearMap.extendOfNorm_eq hS ⟨_,hb⟩ u
  refine ⟨he,LinearMap.opNorm_extendOfNorm_le hS (Real.sqrt_nonneg _) hb,?_⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0,left_mem_Icc.mpr hT⟩
  have hc : Continuous (fun p => denseInitialPivotTrace hT S a E p t₀) :=
    (ContinuousMap.evalCLM ℝ t₀).continuous.comp (denseInitialPivotTrace hT S a E).continuous
  intro p
  exact hS.induction (by
    rintro _ ⟨u,rfl⟩
    change denseInitialPivotTrace hT S a E (S u) t₀ = S u
    rw [he,homogeneousAffinePivotTrace_apply,affineZeroTracePivot_initial]) (isClosed_eq hc continuous_id) p

end DufetelleMath.Analysis
