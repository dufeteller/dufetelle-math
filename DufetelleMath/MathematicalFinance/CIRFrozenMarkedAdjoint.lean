/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenJetAction
import DufetelleMath.MathematicalFinance.CIRPositiveMarkedActions

/-! The finite marked adjoint from relative scalar fields on each interval. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirFrozenMarkGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFrozenMarkGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "J" => hilbertPivotMass S
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))

local notation "F" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (F × F × F)
local notation "Flux" => cirLocalHorizontalFluxCoefficientMap hν hr j heavy
local notation "K" => cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy Flux
local notation "Ref[" t "]" => HasCIRFrozenReference (T := t) hν hr ξ j heavy
local notation "Rep[" t "]" => RepresentsCIRFrozenAction (T := t) hν hr ξ j heavy

/-- Analytic scalar increments and fixed measurable reference coefficients
suffice for signed Borel marks. The action is constructed here, and its
terminal maps are identified on a common neighborhood of the market. -/
theorem exists_cirFrozenMarkedAdjoint
    {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : D} {n : ℕ} (T : Fin n → ℝ) (hT : ∀ i, 0 ≤ T i)
    (b : Fin n → ℝ → W) (L σ q : Fin n → ℝ → F)
    {M N κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (h : ∀ i, Ref[T i] (b i) (L i) (σ i) (q i) M N κ k)
    (w d p : Fin n → E → ℝ × (ℝ × ℝ) → ℝ) {C ε : ℝ}
    (hf : ∀ i, IsCIRFrozenJetData μe (w i) (d i) (p i) C)
    (g : D → E) (hg : AnalyticAt ℝ g a) (he : C*‖g a‖ ≤ ε)
    (hs : K M*(M*(5*ε+7*ε/2)) ≤ κ/2)
    (m : Fin n → ℝ × ℝ → ℝ) {R : Fin n → ℝ}
    (hm : ∀ i, Measurable (m i)) (hb : ∀ i, ∀ᵐ z ∂μe, ‖m i z‖ ≤ R i)
    (payoff : H →L[ℝ] ℝ) {initial : D → H} (hi : AnalyticAt ℝ initial a) :
    let mark := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
    ∃ (X : ∀ i, D → B[T i]) (Z : Fin n → D → H →L[ℝ] H),
      (∀ i y, Rep[T i] (b i) (L i) (σ i) (q i)
        (w i (g y)) (d i (g y)) (p i (g y)) (X i y)) ∧
      (∀ i, IsCIRLocalPivotAction j heavy (X i a) (κ/2) k) ∧
      (∀ᶠ y in 𝓝 a, ∀ i, IsPivotActionTerminal (hT i) S (X i y) (Z i y)) ∧
      HasMarkedAdjointAt a (List.ofFn fun i => (Z i,mark i)) initial payoff := by
  intro mark
  choose A hA using fun i => exists_cirFrozenJetAction hν hr ξ j heavy (h i) (hf i)
  let X := fun i => A i ∘ g
  have ha (i) : AnalyticAt ℝ (X i) a := ((hA i).2.2 (g a)).comp hg
  have hl (i) : IsCIRLocalPivotAction j heavy (X i a) (κ/2) k :=
    RepresentsCIRFrozenAction.local_of_small hν hr ξ j heavy
      (h i) (hf i) ((hA i).1 (g a)) he hs
  have Hz := exists_cirMarkedActionAdjoint hν hr j heavy T hT X ha (half_pos hκ) hk
    (fun i => IsCIRLocalPivotAction.garding j heavy (hl i)) m hm hb payoff hi
  exact Hz.elim fun Z hz => ⟨X,Z,fun i y => (hA i).1 (g y),hl,hz⟩

end DufetelleMath.MathematicalFinance
