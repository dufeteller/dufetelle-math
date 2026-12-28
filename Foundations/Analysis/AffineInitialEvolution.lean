/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass
import Foundations.Analysis.BochnerOperatorFamilyJetNorm
import Foundations.Analysis.ConstantBochnerTimeNorm
import Foundations.Analysis.ZeroTracePivotTraceMap

/-! Affine initial data in the spatial energy domain for a zero-trace evolution inverse. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}

local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)
local notation "G" S => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)

private noncomputable def initialConstantState (u₀ : V) : Lp V 2 τ :=
  (memLp_const (p := 2) (μ := τ) u₀).toLp (fun _ => u₀)

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private theorem initialConstantState_ae (u₀ : V) :
    initialConstantState (T := T) u₀ =ᵐ[τ] fun _ => u₀ :=
  (memLp_const (p := 2) (μ := τ) u₀).coeFn_toLp

/-- Solve for the zero-trace correction to the time-constant initial
state after subtracting the spatial load of that state. -/
noncomputable def affineInitialEvolutionCorrection (S : V →L[ℝ] H) (a : A)
    (E : (G S) ≃L[ℝ] F) (u₀ : V) (f : F) : G S :=
  E.symm (f-lpTopOperatorFamily τ 2 a (initialConstantState u₀))

/-- The total pivot realizes the spatial initial state and its
zero-trace correction satisfies the inhomogeneous equation. -/
theorem affineInitialEvolutionCorrection_spec (hT : 0 ≤ T) (S : V →L[ℝ] H) (a : A)
    (E : (G S) ≃L[ℝ] F) (hE : E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a)
    (u₀ : V) (f : F) :
    let g := affineInitialEvolutionCorrection S a E u₀ f
    let tr := (ContinuousMap.const (Icc (0 : ℝ) T) (S u₀))+zeroTracePivotTrace hT S g
    tr ⟨0,left_mem_Icc.mpr hT⟩ = S u₀ ∧
      (∀ᵐ t ∂τ, tr (clampTimeInterval hT t) = S (u₀+g.val.1 t)) ∧
      (∀ᵐ t ∂τ, g.val.2 t + a t (u₀+g.val.1 t) = f t) := by
  intro g tr
  obtain ⟨h0,htr,_⟩ := zeroTracePivotTrace_spec hT S g
  have ht := (mem_timeContinuousImageGraph_iff hT S (zeroTracePivotTrace hT S g) g.val.1).mp htr
  refine ⟨?_,ht.mono ?_,?_⟩
  · change S u₀+zeroTracePivotTrace hT S g ⟨0,left_mem_Icc.mpr hT⟩ = S u₀
    rw [h0,add_zero]
  · intro t h
    change S u₀+zeroTracePivotTrace hT S g (clampTimeInterval hT t) = S (u₀+g.val.1 t)
    exact congrArg (S u₀ + ·) h |>.trans (map_add S _ _).symm
  let J := hilbertPivotMass S
  let L := lpTopOperatorFamily τ 2 a
  let u := initialConstantState (T := T) u₀
  have he : zeroTraceEvolutionOfClass J a g = f-L u := by
    rw [← hE]
    exact E.apply_symm_apply _
  change g.val.2+L g.val.1 = f-L u at he
  filter_upwards [Lp.coeFn_add g.val.2 (L g.val.1),Lp.coeFn_sub f (L u),
    lpTopOperatorFamily_ae a g.val.1,lpTopOperatorFamily_ae a u,
    initialConstantState_ae (T := T) u₀] with t he₁ he₂ hg hu hinit
  have h := congrArg (fun q : F => q t) he
  rw [he₁,he₂,Pi.add_apply,Pi.sub_apply,hg,hu] at h
  change u t = u₀ at hinit
  rw [hinit] at h
  rw [map_add]
  calc
    g.val.2 t + (a t u₀ + a t (g.val.1 t)) =
        (g.val.2 t + a t (g.val.1 t)) + a t u₀ := by abel
    _ = _ := by rw [h,sub_add_cancel]

/-- The correction is controlled without increasing the form budget; the
load of the initial state has the exact square-root time factor. -/
theorem norm_affineInitialEvolutionCorrection_le (hT : 0 ≤ T) (S : V →L[ℝ] H) (a : A)
    (E : (G S) ≃L[ℝ] F) (u₀ : V) (f : F) :
    ‖affineInitialEvolutionCorrection S a E u₀ f‖ ≤
      ‖E.symm.toContinuousLinearMap‖*(‖f‖+‖a‖*(Real.sqrt T*‖u₀‖)) := by
  let L := lpTopOperatorFamily τ 2 a
  let u := initialConstantState (T := T) u₀
  have h₀ : ‖u‖ = Real.sqrt T*‖u₀‖ := norm_toLp_constant_on_initialInterval T hT u₀
  have hL : ‖L u‖ ≤ ‖a‖*‖u‖ :=
    L.le_of_opNorm_le (norm_lpTopOperatorFamily_apply_le a) u
  change ‖E.symm (f-L u)‖ ≤ _
  refine (E.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← h₀]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hL)

end DufetelleMath.Analysis
