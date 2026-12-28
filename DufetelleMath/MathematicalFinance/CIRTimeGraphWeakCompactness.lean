/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeGraphShiftBound
import DufetelleMath.MathematicalFinance.CIRPhysicalJetTypes
import Foundations.Analysis.ZeroTraceDualWeakLimit

/-! Weak compactness in the physical zero-trace graph, whose second coordinate is dual-valued. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 45000
set_option Elab.async false

namespace DufetelleMath.Analysis

/-- Weak compactness of the entire graph, using Riesz representation only
on the underlying Hilbert space, with no extra structure on its dual. -/
theorem exists_zeroTraceTimeGraph_dual_subseq_weak_all_of_norm_le
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ] [SeparableSpace (Lp X 2 μ)]
    (J : X →L[ℝ] (X →L[ℝ] ℝ)) (a : ℝ) (g : ℕ → zeroTraceTimeGraph (μ := μ) J a)
    {C : ℝ} (hC : ∀ n, ‖g n‖ ≤ C) :
    ∃ G : zeroTraceTimeGraph (μ := μ) J a, ‖G‖ ≤ C ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ L : zeroTraceTimeGraph (μ := μ) J a →L[ℝ] ℝ,
          Tendsto (fun n => L (g (k n))) atTop (𝓝 (L G)) := by
  obtain ⟨G,hG,k,hk,h₁,h₂⟩ := exists_zeroTraceTimeGraph_dual_subseq_weak_of_norm_le J a g hC
  exact ⟨G,hG,k,hk,tendsto_dual_submodule_prod_of_coordinates
    (zeroTraceTimeGraph (μ := μ) J a) (fun n => g (k n)) G h₁ h₂⟩

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {T : ℝ} (ν rate j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "G₀" => cirPhysicalJetTimeGraph ν rate j T heavy

/-- The same bound holds at the weak limit in the physical time graph,
including every continuous functional on both coordinates together. -/
theorem exists_cirPhysicalJetTimeGraph_subseq_weak_of_norm_le
    (g : ℕ → G₀) (C : ℝ) (hC : ∀ n, ‖g n‖ ≤ C) :
    ∃ G : G₀, ‖G‖ ≤ C ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ L : G₀ →L[ℝ] ℝ, Tendsto (fun n => L (g (k n))) atTop (𝓝 (L G)) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μe))
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let N : NormedAddCommGroup V := (cirClosedEnergyGraph ν rate μe).normedAddCommGroup
  let I : @InnerProductSpace ℝ V _ N.toSeminormedAddCommGroup :=
    inferInstanceAs (InnerProductSpace ℝ (cirClosedEnergyGraph ν rate μe))
  exact exists_zeroTraceTimeGraph_dual_subseq_weak_all_of_norm_le J 0 g hC

end DufetelleMath.MathematicalFinance
