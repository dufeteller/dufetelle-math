/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRAnalyticLocalCurrent
import DufetelleMath.MathematicalFinance.CIRPositiveMarkedActions

/-! Marked price adjoints for analytic local perturbations of a propagator. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

set_option backward.isDefEq.respectTransparency false

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "J" => hilbertPivotMass S
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))

local notation "Form" => (V →L[ℝ] V →L[ℝ] ℝ)
local notation "Pert[" t "]" =>
  HasCIRAnalyticLocalCurrent (ν := ν) (rate := rate) (T := t) j

include hν hr in
/-- Each increment has an operator bound on the time slices at the
market. The same positive margin then applies to any schedule, including
zero time steps. The adjoint handles signed bounded Borel marks. -/
theorem exists_cirPerturbedMarkedAdjoint {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : D} {n : ℕ} (T : Fin n → ℝ) (hT : ∀ i, 0 ≤ T i)
    (L : ∀ i, D → B[T i]) (ha : ∀ i, AnalyticAt ℝ (L i) p)
    {κ k δ : ℝ} (hδ : δ < κ) (hk : 0 ≤ k)
    (hl : ∀ i, IsCIRLocalPivotAction j false (L i p) κ k)
    (A : Fin n → ℝ → D → Form) (hA : ∀ i, Pert[T i] (A i) p δ)
    (m : Fin n → ℝ × ℝ → ℝ) {M : Fin n → ℝ}
    (hm : ∀ i, Measurable (m i)) (hb : ∀ i, ∀ᵐ z ∂μe, ‖m i z‖ ≤ M i)
    (payoff : H →L[ℝ] ℝ) {initial : D → H} (hi : AnalyticAt ℝ initial p) :
    let mark := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
    ∃ (X : ∀ i, D → B[T i]) (Z : Fin n → D → H →L[ℝ] H),
      let steps := List.ofFn fun i => (Z i,mark i)
      (∀ i y, RepresentsPivotAction (X i y) (fun t => A i t y)) ∧
      (∀ i, IsCIRLocalPivotAction j false (L i p + X i p) (κ-δ) k) ∧
      (∀ᶠ y in 𝓝 p, ∀ i, IsPivotActionTerminal (hT i) S (L i y + X i y) (Z i y)) ∧
      HasMarkedAdjointAt p steps initial payoff ∧
      ((∀ i, 0 ≤ M i) → (∀ i, ∀ᵐ z ∂μe, 0 ≤ m i z) →
        ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ᵐ z ∂μe, 0 ≤ markedLinearPropagation steps p v z) := by
  intro mark
  choose X hX using hA
  let G := fun i y => L i y + X i y
  have hc : ∀ i, AnalyticAt ℝ (G i) p := fun i => (ha i).add (hX i).1
  have hpos := sub_pos.mpr hδ
  have hg (i) : IsCIRLocalPivotAction j false (G i p) (κ-δ) k :=
    IsCIRLocalPivotAction.perturb j false (hl i) (hX i).2.2
  have hz := exists_cirMarkedActionAdjoint hν hr j false T hT G hc hpos hk
    (fun i => IsCIRLocalPivotAction.garding j false (hg i)) m hm hb payoff hi
  refine hz.elim fun Z hZ => ⟨X,Z,fun i => (hX i).2.1,hg,hZ.1,hZ.2,?_⟩
  intro hM hm₀ v hv
  exact ae_nonneg_cirMarkedActions hν hr j false p T hT (fun i => G i p)
    hpos.le hk hg Z hZ.1.self_of_nhds m hm hM hb hm₀ v hv

end DufetelleMath.MathematicalFinance
