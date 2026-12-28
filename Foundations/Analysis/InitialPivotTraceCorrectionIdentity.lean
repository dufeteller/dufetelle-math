/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.InitialPivotTracePerturbation
import Foundations.Analysis.DenseInitialPivotEquation

/-! Identify the analytic trace correction with the weak pivot evolution. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ}

local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "G" S => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)

/-- The state for a changed form is the reference state minus the actual
zero-trace response to the change in the form applied to that reference state. -/
theorem denseInitialPivotBochnerState_correction {κ k : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hk : 0 ≤ k)
    (S : V →L[ℝ] H) (hS : DenseRange S) (a₀ a₁ : A)
    (E₀ E₁ : (G S) ≃L[ℝ] F)
    (hE₀ : E₀.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a₀)
    (hE₁ : E₁.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a₁)
    (hG₀ : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a₀ t u u+k/2*‖S u‖^2)
    (hG₁ : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a₁ t u u+k/2*‖S u‖^2) (p : H) :
    let x := denseInitialPivotBochnerState S a₀ E₀ p
    let g := E₁.symm (lpTopOperatorFamily τ 2 (a₁-a₀) x)
    denseInitialPivotBochnerState S a₁ E₁ p = x-g.val.1 := by
  intro x g
  let J := hilbertPivotMass S
  let M := J.compLpL 2 τ
  let P : F →L[ℝ] F := timePrimitiveLp 0
  let C := Lp.const 2 τ (initialPivotDual S p)
  let L : A →L[ℝ] U →L[ℝ] F := lpTopOperatorFamily τ 2
  have h₀ := denseInitialPivotBochnerState_equation hT hκ hk S hS a₀ E₀ hE₀ hG₀ p
  have h₁ := denseInitialPivotBochnerState_equation hT hκ hk S hS a₁ E₁ hE₁ hG₁ p
  apply uniqueness_initialPivotBochnerState S a₁ E₁ hE₁ p _ _ h₁
  have hm : M g.val.1-P g.val.2 = 0 := g.property
  have he : zeroTraceEvolutionOfClass J a₁ g = L (a₁-a₀) x :=
    (DFunLike.congr_fun hE₁ g).symm.trans (E₁.apply_symm_apply _)
  change g.val.2+L a₁ g.val.1 = L (a₁-a₀) x at he
  have hd : L (a₁-a₀) x = L a₁ x-L a₀ x := DFunLike.congr_fun (map_sub L a₁ a₀) x
  change M x-C = P (-(L a₀ x)) at h₀
  change M (x-g.val.1)-C = P (-(L a₁ (x-g.val.1)))
  rw [map_sub M,sub_right_comm,h₀,sub_eq_zero.mp hm,← map_sub P]
  apply congrArg P
  rw [map_sub (L a₁),neg_sub]
  have hg : g.val.2 = L a₁ x-L a₀ x-L a₁ g.val.1 := eq_sub_of_add_eq (he.trans hd)
  rw [hg]
  abel

/-- The corrected path is the continuous pivot trace of the changed weak
energy state, including the initial value at time zero. -/
theorem correctedInitialPivotTrace_eq_denseInitialPivotTrace {κ k : ℝ} (hT : 0 ≤ T)
    (hκ : 0 < κ) (hk : 0 ≤ k) (S : V →L[ℝ] H) (hS : DenseRange S) (a₀ a₁ : A)
    (E₀ E₁ : (G S) ≃L[ℝ] F)
    (hE₀ : E₀.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a₀)
    (hE₁ : E₁.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a₁)
    (hG₀ : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a₀ t u u+k/2*‖S u‖^2)
    (hG₁ : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a₁ t u u+k/2*‖S u‖^2) :
    correctedInitialPivotTrace hT S a₀ (denseInitialPivotTrace hT S a₀ E₀)
      (denseInitialPivotBochnerState S a₀ E₀) a₁ = denseInitialPivotTrace hT S a₁ E₁ := by
  ext1 p
  let r₀ := denseInitialPivotTrace hT S a₀ E₀ p
  let r₁ := denseInitialPivotTrace hT S a₁ E₁ p
  let x₀ := denseInitialPivotBochnerState S a₀ E₀ p
  let x₁ := denseInitialPivotBochnerState S a₁ E₁ p
  let g := E₁.symm (lpTopOperatorFamily τ 2 (a₁-a₀) x₀)
  let tr := zeroTracePivotTrace hT S g
  let t₀ : Icc (0 : ℝ) T := ⟨0,left_mem_Icc.mpr hT⟩
  have hInv : (zeroTraceEvolutionOfClass (hilbertPivotMass S) a₁).inverse = E₁.symm.toContinuousLinearMap := by
    rw [← hE₁,ContinuousLinearMap.inverse_equiv]
  have htrace : correctedInitialPivotTrace hT S a₀ (denseInitialPivotTrace hT S a₀ E₀)
      (denseInitialPivotBochnerState S a₀ E₀) a₁ p = r₀-tr := by
    let y := lpTopOperatorFamily τ 2 (a₁-a₀) x₀
    let R := zeroTracePivotTrace hT S
    let E := zeroTraceEvolutionOfClass (hilbertPivotMass S) a₁
    change r₀-R (E.inverse y) = r₀-R (E₁.symm y)
    exact congrArg (fun z : G S => r₀-R z) (DFunLike.congr_fun hInv y)
  rw [htrace]
  change r₀-tr = r₁
  have hx : x₁ = x₀-g.val.1 := denseInitialPivotBochnerState_correction hT hκ hk S hS a₀ a₁ E₀ E₁ hE₀ hE₁ hG₀ hG₁ p
  have hi₀ : (r₀,x₀) ∈ timeContinuousImageGraph hT S :=
    (denseInitialPivotBochnerState_spec hT hκ hk S hS a₀ E₀ hE₀ hG₀).2.2 p
  have hi₁ : (r₁,x₁) ∈ timeContinuousImageGraph hT S :=
    (denseInitialPivotBochnerState_spec hT hκ hk S hS a₁ E₁ hE₁ hG₁).2.2 p
  have htr : (tr,g.val.1) ∈ timeContinuousImageGraph hT S := (zeroTracePivotTrace_spec hT S g).2.1
  let K : Submodule ℝ (C(Icc (0 : ℝ) T,H) × U) := timeContinuousImageGraph hT S
  have hdiff : (r₀,x₀)-(tr,g.val.1) ∈ K := K.sub_mem hi₀ htr
  have hU : (r₀-tr,x₁) ∈ K :=
    (congrArg (fun u : U => (r₀-tr,u) ∈ K) hx).mpr hdiff
  have hz' : (r₀-tr,x₁)-(r₁,x₁) ∈ K := K.sub_mem hU hi₁
  have hz : (r₀-tr-r₁,(0 : U)) ∈ K :=
    (congrArg (fun u : U => (r₀-tr-r₁,u) ∈ K) (sub_self x₁)).mp hz'
  have h₀ : (r₀-tr-r₁) t₀ = 0 := by
    change r₀ t₀-tr t₀-r₁ t₀ = 0
    have e₀ : r₀ t₀ = p := (denseInitialPivotTrace_spec hT hκ hk S hS a₀ E₀ hE₀ hG₀).2.2 p
    have e₁ : r₁ t₀ = p := (denseInitialPivotTrace_spec hT hκ hk S hS a₁ E₁ hE₁ hG₁).2.2 p
    have et : tr t₀ = 0 := (zeroTracePivotTrace_spec hT S g).1
    exact (congrArg (fun z : H => z-tr t₀-r₁ t₀) e₀).trans (by rw [et,e₁,sub_zero,sub_self])
  exact sub_eq_zero.mp (continuousPivotTrace_unique hT S 0 (r₀-tr-r₁) 0 h₀ rfl hz
    ((timeContinuousImageGraph hT S).zero_mem))

end DufetelleMath.Analysis
