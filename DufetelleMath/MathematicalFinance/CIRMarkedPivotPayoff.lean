/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MarkedPropagationRemainder
import DufetelleMath.MathematicalFinance.CIRAnalyticLocalPivotTerminal
import Mathlib.Data.List.OfFn

/-! Finite marked payoffs on a stationary CIR pivot. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirMarkedPivotGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMarkedPivotGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "J" => hilbertPivotMass S
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "G[" t "]" => (zeroTraceTimeGraph (μ := τ[t]) J 0 : Type)
local notation "Y[" t "]" => (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type)
local notation "A[" t "]" => (Lp (V →L[ℝ] V →L[ℝ] ℝ) ⊤ τ[t] : Type)

include hν hr in
/-- Frozen CIR interval forms with analytic dependence and an invertible
physical reference give an analytic payoff for every finite list of fixed marks. -/
theorem exists_analytic_cirMarkedPivotPayoff {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {d₀ : D} {n : ℕ} (T : Fin n → ℝ) (hT : ∀ i, 0 ≤ T i)
    (a : ∀ i, D → A[T i]) (ha : ∀ i, AnalyticAt ℝ (a i) d₀)
    (E₀ : ∀ i, G[T i] ≃L[ℝ] Y[T i])
    (hE₀ : ∀ i, (E₀ i).toContinuousLinearMap = zeroTraceEvolutionOfClass J (a i d₀))
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ i, ∀ᵐ t ∂τ[T i], ∀ u, κ*‖u‖^2 ≤ a i d₀ t u u+k/2*‖S u‖^2)
    (mark : Fin n → H →L[ℝ] H) (payoff : H →L[ℝ] ℝ)
    {initial : D → H} (hInitial : AnalyticAt ℝ initial d₀) :
    ∃ (E : ∀ i, D → G[T i] ≃L[ℝ] Y[T i]),
      (∀ i, ∀ᶠ p in 𝓝 d₀, (E i p).toContinuousLinearMap = zeroTraceEvolutionOfClass J (a i p)) ∧
      let P (i : Fin n) (p : D) : H →L[ℝ] H :=
        (ContinuousMap.evalCLM ℝ ⟨T i,right_mem_Icc.mpr (hT i)⟩).comp (denseInitialPivotTrace (hT i) S (a i p) (E i p))
      let steps := List.ofFn (fun i => (P i,mark i))
      let f (p : D) := payoff (markedLinearPropagation steps p (initial p))
      AnalyticAt ℝ f d₀ ∧ ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
        ∀ d ∈ ball d₀ r, |f d-f d₀-fderiv ℝ f d₀ (d-d₀)| ≤ C*‖d-d₀‖^2 := by
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  have hdense := denseRange_cirClosedEnergyGraph_state hν hr j heavy
  choose E hE hA using fun i => exists_analytic_denseInitialPivotTerminal_of_reference (hT i) hκ hk S hdense
    (ha i) (E₀ i) (hE₀ i) (hG i)
  refine ⟨E,fun i => (hE i).mono fun p h => h.1,?_⟩
  let P (i : Fin n) (p : D) : H →L[ℝ] H :=
    (ContinuousMap.evalCLM ℝ ⟨T i,right_mem_Icc.mpr (hT i)⟩).comp (denseInitialPivotTrace (hT i) S (a i p) (E i p))
  let steps := List.ofFn (fun i => (P i,mark i))
  have hs : ∀ step ∈ steps, AnalyticAt ℝ step.1 d₀ := by
    intro step hStep
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' (fun i : Fin n => (P i,mark i)) step).mp hStep
    exact hA i
  exact ⟨analyticAt_markedLinearPropagation steps d₀ hs hInitial payoff,
    exists_markedLinearPropagation_quadratic_remainder steps d₀ hs hInitial payoff⟩

end DufetelleMath.MathematicalFinance
