/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandAction

/-! The marked price adjoint for a reference with a local form correction. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))

local notation "F" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (F × F × F)
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "Z₀" => (ℝ × ℝ)
local notation "Loc" => cirLocalSpatialForm hν hr ξ j false

local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace I]
local notation "Pred" => (D → I → Y → Prop)

local notation "Ref" => HasCIRBandAction (ν := ν) (rate := rate) j
local notation "Var" => HasCIRBandCorrection (ν := ν) (rate := rate) j
local notation "Sum" => IsCIRFormSum (ν := ν) (rate := rate) j

/-- A common realization for all marks in a finite schedule, including
signed marks. Terminal actions are valid locally around the market. -/
def HasCIRFormAdjoint (P : Pred) (x : D) : Prop :=
  ∀ {n : ℕ} (T : Fin n → ℝ) (hT : ∀ i, 0 ≤ T i)
    (θ : Fin n → ℝ → I), (∀ i, Measurable (θ i)) →
    ∀ (m : Fin n → Z₀ → ℝ) {M : Fin n → ℝ}
    (hm : ∀ i, Measurable (m i)) (hb : ∀ i, ∀ᵐ z ∂μe, ‖m i z‖ ≤ M i)
    (payoff : H →L[ℝ] ℝ) {initial : D → H}, AnalyticAt ℝ initial x →
    let mark := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
    ∃ (X : ∀ i, D → B[T i]) (Z : Fin n → D → H →L[ℝ] H),
      let steps := List.ofFn fun i => (Z i,mark i)
      (∀ i y, ∃ A : ℝ → Y, RepresentsPivotAction (X i y) A ∧ ∀ t, P y (θ i t) (A t)) ∧
      (∀ᶠ y in 𝓝 x, ∀ i, IsPivotActionTerminal (hT i) S (X i y) (Z i y)) ∧
      HasMarkedAdjointAt x steps initial payoff ∧
      ((∀ i, 0 ≤ M i) → (∀ i, ∀ᵐ z ∂μe, 0 ≤ m i z) →
        ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ᵐ z ∂μe, 0 ≤ markedLinearPropagation steps x v z)

include hν hr in
theorem HasCIRBandAction.perturbedAdjoint {P Q : Pred} {x : D} {κ k δ : ℝ}
    (h : Ref P x κ k) (v : Var Q x δ) (hδ : δ < κ) (hk : 0 ≤ k) :
    HasCIRFormAdjoint (ν := ν) (rate := rate) j (Sum P Q) x := by
  intro n T hT θ hθ m M hm hb payoff initial hi mark
  choose L hL using fun i => h (T i) (θ i) (hθ i)
  choose A hA using fun i => v (T i) (θ i) (hθ i)
  have he := exists_cirPerturbedMarkedAdjoint hν hr j T hT L (fun i => (hL i).1) hδ hk
    (fun i => (hL i).2.1) A (fun i => (hA i).1) m hm hb payoff hi
  refine he.elim fun X hX => hX.elim fun Z hZ =>
    ⟨fun i y => L i y + X i y,Z,?_,hZ.2.2⟩
  intro i y
  refine ((hL i).2.2 y).elim fun F₀ hF => ⟨_,hF.1.add (hZ.1 i y),?_⟩
  exact fun t => ⟨_,_,rfl,hF.2 t,(hA i).2 t y⟩

end DufetelleMath.MathematicalFinance
