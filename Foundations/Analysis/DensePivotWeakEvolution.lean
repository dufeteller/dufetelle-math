/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DenseInitialPivotEquation

/-! Simultaneous trace and weak-energy characterization of dense-pivot evolution. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "G" S => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)
local notation "P" => C(Icc (0 : ℝ) T,H)

/-- The state solves the homogeneous weak primitive equation with the
specified datum in the pivot. -/
def initialPivotBochnerWeakEquation (S : V →L[ℝ] H) (a : A) (p : H) (u : U) : Prop :=
  (hilbertPivotMass S).compLpL 2 τ u-Lp.const 2 τ (initialPivotDual S p) = timePrimitiveLp 0 (-(lpTopOperatorFamily τ 2 a u))

variable [CompleteSpace V] [CompleteSpace H]

/-- The bounded trace and weak solution maps are compatible and have the
stated Gårding energy bounds. The pivot equation characterizes the energy state. -/
theorem exists_densePivotWeakEvolution {κ k : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hk : 0 ≤ k)
    (S : V →L[ℝ] H) (hS : DenseRange S) (a : A) (E : (G S) ≃L[ℝ] F)
    (hE : E.toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) a)
    (hG : ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a t u u+k/2*‖S u‖^2) :
    ∃ (R : H →L[ℝ] P) (X : H →L[ℝ] U), R = denseInitialPivotTrace hT S a E ∧
      ‖R‖ ≤ Real.sqrt (Real.exp (k*T)) ∧ ‖X‖ ≤ Real.sqrt ((1+k*T*Real.exp (k*T))/κ) ∧
      (∀ p, R p ⟨0,left_mem_Icc.mpr hT⟩ = p) ∧
      (∀ p, (R p,X p) ∈ timeContinuousImageGraph hT S) ∧
      ∀ p u, initialPivotBochnerWeakEquation S a p u ↔ u = X p := by
  obtain ⟨_,hr,hi⟩ := denseInitialPivotTrace_spec hT hκ hk S hS a E hE hG
  obtain ⟨_,hx,hg⟩ := denseInitialPivotBochnerState_spec hT hκ hk S hS a E hE hG
  refine ⟨denseInitialPivotTrace hT S a E,denseInitialPivotBochnerState S a E,rfl,hr,hx,hi,hg,?_⟩
  intro p u
  have hw : initialPivotBochnerWeakEquation S a p (denseInitialPivotBochnerState S a E p) :=
    denseInitialPivotBochnerState_equation hT hκ hk S hS a E hE hG p
  exact ⟨fun hu => uniqueness_initialPivotBochnerState S a E hE p u _ hu hw,fun he => he.symm ▸ hw⟩

end DufetelleMath.Analysis
