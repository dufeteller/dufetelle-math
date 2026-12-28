/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.InitialPivotTraceCorrectionIdentity

/-! Analyticity of the actual dense-pivot evolution and its terminal propagator. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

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

/-- The actual bounded evolution of arbitrary initial pivot data is
analytic wherever the local zero-trace problems satisfy the energy budget. -/
theorem analyticAt_denseInitialPivotTrace {κ k : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hk : 0 ≤ k)
    (S : V →L[ℝ] H) (hS : DenseRange S) {a : D → A} {d : D}
    (E : D → (G S) ≃L[ℝ] F) (ha : AnalyticAt ℝ a d)
    (hLocal : ∀ᶠ p in 𝓝 d, (E p).toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) (a p) ∧
      ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a p t u u+k/2*‖S u‖^2) :
    AnalyticAt ℝ (fun p => denseInitialPivotTrace hT S (a p) (E p)) d := by
  have hd := hLocal.self_of_nhds
  let E₀ := E d
  let a₀ := a d
  let R := denseInitialPivotTrace hT S a₀ E₀
  let U := denseInitialPivotBochnerState S a₀ E₀
  have hInv : (zeroTraceEvolutionOfClass (hilbertPivotMass S) a₀).IsInvertible := ⟨E₀,hd.1⟩
  have h : AnalyticAt ℝ (fun p => correctedInitialPivotTrace hT S a₀ R U (a p)) d :=
    (analyticAt_correctedInitialPivotTrace hT S a₀ R U hInv).comp ha
  apply h.congr
  filter_upwards [hLocal] with p hp
  exact correctedInitialPivotTrace_eq_denseInitialPivotTrace hT hκ hk S hS a₀ (a p) E₀ (E p)
    hd.1 hp.1 hd.2 hp.2

/-- Taking the terminal trace of the dense-pivot evolution supplies an
analytic interval propagator for the marked recursion. -/
theorem analyticAt_denseInitialPivotTerminal {κ k : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hk : 0 ≤ k)
    (S : V →L[ℝ] H) (hS : DenseRange S) {a : D → A} {d : D}
    (E : D → (G S) ≃L[ℝ] F) (ha : AnalyticAt ℝ a d)
    (hLocal : ∀ᶠ p in 𝓝 d, (E p).toContinuousLinearMap = zeroTraceEvolutionOfClass (hilbertPivotMass S) (a p) ∧
      ∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ a p t u u+k/2*‖S u‖^2) :
    let L : P →L[ℝ] H := ContinuousMap.evalCLM ℝ ⟨T,right_mem_Icc.mpr hT⟩
    AnalyticAt ℝ (fun p => L.comp (denseInitialPivotTrace hT S (a p) (E p))) d := by
  intro L
  have hL : AnalyticAt ℝ (fun _ : D => L) d := analyticAt_const
  exact analyticAt_clm_comp hL (analyticAt_denseInitialPivotTrace hT hκ hk S hS E ha hLocal)

end DufetelleMath.Analysis
