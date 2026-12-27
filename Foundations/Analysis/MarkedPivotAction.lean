/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotActionTerminal
import Foundations.Analysis.MarkedPropagationAdjoint
import Mathlib.Data.List.OfFn

/-! Analytic propagation and the backward adjoint for finite marked observations. -/

open TopologicalSpace Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "Step" => ((D → H →L[ℝ] H) × (H →L[ℝ] H))

/-- Analyticity, the two components of the adjoint, and the price remainder.
The initial state may itself depend on the parameter. -/
def HasMarkedAdjointAt (d : D) (steps : List Step) (initial : D → H)
    (payoff : H →L[ℝ] ℝ) : Prop :=
  let f := fun p => payoff (markedLinearPropagation steps p (initial p))
  let adj := markedPropagationAdjoint d payoff steps (initial d)
  AnalyticAt ℝ f d ∧
    HasFDerivAt f (adj.1.comp (fderiv ℝ initial d) + adj.2) d ∧
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ p ∈ ball d r,
      |f p - f d - fderiv ℝ f d (p-d)| ≤ C * ‖p-d‖^2

theorem hasMarkedAdjointAt_of_analytic (d : D) (steps : List Step) (initial : D → H)
    (payoff : H →L[ℝ] ℝ) (h : ∀ step ∈ steps, AnalyticAt ℝ step.1 d)
    (hi : AnalyticAt ℝ initial d) :
    HasMarkedAdjointAt d steps initial payoff :=
  ⟨analyticAt_markedLinearPropagation steps d h hi payoff,
    hasFDerivAt_markedPropagationAdjoint d payoff steps (fun a ha => (h a ha).differentiableAt)
      hi.differentiableAt.hasFDerivAt,
    exists_markedLinearPropagation_quadratic_remainder steps d h hi payoff⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [SeparableSpace V] [CompleteSpace H]

local notation "τ[" t "]" => volume.restrict (Ioc (0 : ℝ) t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type _) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type _))

/-- The actions on the successive intervals need only be analytic at
the parameter of interest. Invertibility follows from the energy bounds. -/
theorem exists_markedPivotActionAdjoint (S : V →L[ℝ] H)
    (hS : Function.Injective S) (hd : DenseRange S) {d : D} {n : ℕ}
    (T : Fin n → ℝ) (hT : ∀ i, 0 ≤ T i)
    (L : ∀ i, D → B[T i]) (ha : ∀ i, AnalyticAt ℝ (L i) d)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ i, IsPivotActionGarding S (L i d) κ k)
    (mark : Fin n → H →L[ℝ] H) (payoff : H →L[ℝ] ℝ)
    {initial : D → H} (hi : AnalyticAt ℝ initial d) :
    ∃ Z : Fin n → D → H →L[ℝ] H,
      (∀ᶠ p in 𝓝 d, ∀ i, IsPivotActionTerminal (hT i) S (L i p) (Z i p)) ∧
      HasMarkedAdjointAt d (List.ofFn fun i => (Z i,mark i)) initial payoff := by
  choose Z hZ hterm using fun i =>
    exists_analytic_pivotActionTerminal (hT i) S hS hd (L i) (ha i) hκ hk (hG i)
  refine ⟨Z,eventually_all.mpr hterm,hasMarkedAdjointAt_of_analytic d _ initial payoff ?_ hi⟩
  intro a ha'
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' (fun i : Fin n => (Z i,mark i)) a).mp ha'
  exact hZ i

end DufetelleMath.Analysis
