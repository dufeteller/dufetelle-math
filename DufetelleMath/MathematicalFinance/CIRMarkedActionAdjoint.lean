/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MarkedPivotAction
import Foundations.Analysis.DensePivotMarking
import DufetelleMath.MathematicalFinance.CIRMarkedPivotPayoff
import DufetelleMath.MathematicalFinance.CIRUncenteredTimeInverse

/-! Finite signed Borel marks for actions on the closed CIR energy graph. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirMarkedActionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMarkedActionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))

include hν hr in
/-- The action on the space-time energy states is sufficient for this
adjoint. Fixed Borel marks act by multiplication on the actual pivot.
All fixing intervals share a neighborhood of the reference parameter. -/
theorem exists_cirMarkedActionAdjoint {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {d : D} {n : ℕ} (T : Fin n → ℝ) (hT : ∀ i, 0 ≤ T i)
    (L : ∀ i, D → B[T i]) (ha : ∀ i, AnalyticAt ℝ (L i) d)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ i, IsPivotActionGarding S (L i d) κ k)
    (m : Fin n → ℝ × ℝ → ℝ) {M : Fin n → ℝ}
    (hm : ∀ i, Measurable (m i)) (hb : ∀ i, ∀ᵐ z ∂μe, ‖m i z‖ ≤ M i)
    (payoff : H →L[ℝ] ℝ) {initial : D → H} (hi : AnalyticAt ℝ initial d) :
    let mark := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
    ∃ Z : Fin n → D → H →L[ℝ] H,
      (∀ᶠ p in 𝓝 d, ∀ i, IsPivotActionTerminal (hT i) S (L i p) (Z i p)) ∧
      HasMarkedAdjointAt d (List.ofFn fun i => (Z i,mark i)) initial payoff := by
  intro mark
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μe) := inferInstance
  let _ : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μe))
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  exact exists_markedPivotActionAdjoint S (cirClosedEnergyGraph_state_injective hν hr j heavy)
    (denseRange_cirClosedEnergyGraph_state hν hr j heavy) T hT L ha hκ hk hG mark payoff hi

end DufetelleMath.MathematicalFinance
