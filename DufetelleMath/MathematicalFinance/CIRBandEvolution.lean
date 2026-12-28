/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPositiveBandStep

/-! A single positive evolution for all marked schedules at a fixed market. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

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

local notation "Θ" => Icc (0 : ℝ) T₀
local notation "Z₀" => (ℝ × ℝ)
local notation "Op" => (H →L[ℝ] H)

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace I]
    {a : ℝ} {q c r : Icc (0 : ℝ) T₀ → ℝ → ℝ} {ι : I → Icc (0 : ℝ) T₀}
    {w d p : D → I × ℝ → ℝ} {y₀ : D}

local notation "read[" w "," θ "]" => fun t x => w y₀ (θ t,x)
local notation "Step[" θ "]" => IsCIRBandStep hν hr ξ j a (q ∘ ι ∘ θ) (c ∘ ι ∘ θ) (r ∘ ι ∘ θ)
  (read[w,θ]) (read[d,θ]) (read[p,θ])

/-- All terminal operators are selected at once. The values for
reversed intervals are immaterial. The evolution preserves positivity
and agrees with the unique variational operator on each interval. -/
theorem HasCIRBandPriceAdjoint.evolution
    (h : HasCIRBandPriceAdjoint hν hr ξ j a q c r ι w d p y₀)
    {θ : ℝ → I} (hθ : Measurable θ) :
    ∃ Z : ℝ → ℝ → Op,
      (∀ s t, s ≤ t → Step[θ] s t (Z s t)) ∧
      (∀ s t, s ≤ t → ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ᵐ z ∂μe, 0 ≤ Z s t v z) ∧
      (∀ s, Z s s = ContinuousLinearMap.id ℝ H) ∧
      (∀ s t u, s ≤ t → t ≤ u → (Z t u).comp (Z s t) = Z s u) ∧
      (∀ s t (A : Op), Step[θ] s t A → A = Z s t) := by
  classical
  have he (s t : ℝ) (hst : s ≤ t) := HasCIRBandPriceAdjoint.positiveStep hν hr ξ j h hθ hst
  let Z (s t : ℝ) : Op := if hst : s ≤ t then (he s t hst).choose else 0
  have hz (s t : ℝ) (hst : s ≤ t) : Step[θ] s t (Z s t) ∧
      ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ᵐ z ∂μe, 0 ≤ Z s t v z := by
    dsimp only [Z]
    rw [dite_eq_left hst]
    exact (he s t hst).choose_spec
  refine ⟨Z,fun s t hst => (hz s t hst).1,fun s t hst => (hz s t hst).2,?_,?_,?_⟩
  · exact fun s => IsCIRBandStep.diagonal hν hr ξ j (hz s s le_rfl).1
  · exact fun s t u hst htu => IsCIRBandStep.compose hν hr ξ j (hz s u (hst.trans htu)).1
      (hz s t hst).1 (hz t u htu).1
  · exact fun s t A ha => IsCIRBandStep.unique hν hr ξ j ha (hz s t ha.choose).1

end DufetelleMath.MathematicalFinance
