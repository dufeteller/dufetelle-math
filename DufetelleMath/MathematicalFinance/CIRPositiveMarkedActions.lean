/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalPivotAction

/-! Positivity for finite schedules of marked local actions. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirMarkedPositiveGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMarkedPositiveGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ[" t "]" => volume.restrict (Ioc (0 : ℝ) t)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))

include hν hr in
/-- Bounded nonnegative marks and the local action on each interval
preserve the cone at every terminal step. -/
theorem ae_nonneg_cirMarkedActions {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (d : D) {n : ℕ} (T : Fin n → ℝ) (hT : ∀ i, 0 ≤ T i)
    (L : ∀ i, B[T i]) {κ k : ℝ} (hκ : 0 ≤ κ) (hk : 0 ≤ k)
    (hl : ∀ i, IsCIRLocalPivotAction j heavy (L i) κ k)
    (Z : Fin n → D → H →L[ℝ] H)
    (hz : ∀ i, IsPivotActionTerminal (hT i) S (L i) (Z i d))
    (m : Fin n → ℝ × ℝ → ℝ) {M : Fin n → ℝ}
    (hm : ∀ i, Measurable (m i)) (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, ∀ᵐ z ∂μe, ‖m i z‖ ≤ M i)
    (hm₀ : ∀ i, ∀ᵐ z ∂μe, 0 ≤ m i z)
    (p : H) (hp : ∀ᵐ z ∂μe, 0 ≤ p z) :
    let mark := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
    let steps := List.ofFn fun i => (Z i,mark i)
    ∀ᵐ z ∂μe, 0 ≤ markedLinearPropagation steps d p z := by
  intro mark steps
  refine ae_nonneg_markedLinearPropagation steps d p ?_ hp
  intro s hs v hv
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' (fun i : Fin n => (Z i,mark i)) s).mp hs
  exact ⟨IsCIRLocalPivotAction.terminal_nonneg hν hr (hT i) j heavy (hl i) hκ hk (hz i) v hv,
    (boundedPivotMark_positive (hm i) (hM i) (hb i) (hm₀ i)).2 v hv⟩

end DufetelleMath.MathematicalFinance
