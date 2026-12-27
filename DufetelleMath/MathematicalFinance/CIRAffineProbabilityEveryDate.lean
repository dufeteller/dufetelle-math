/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRAffinePositiveProbability
import DufetelleMath.MathematicalFinance.CIRTimePivotProbability

/-! Probability at all dates for the frozen affine CIR equation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirAffineProbabilityTraceGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirAffineProbabilityTraceGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "A" => fun a b c L σ q (t : ℝ) => cirLocalSpatialForm hν hr ξ j heavy (a t) (b t) (c t) (L t) (σ t) (q t)

/-- The frozen homogeneous affine CIR solution with initial relative
density one is nonnegative and centered in the continuous pivot at every
date. Its induced probability measures have the prescribed price marginals. -/
theorem exists_cirAffineLocalEvolution_probability_every_date (a b c L σ q : ℝ → B) {κ k : ℝ}
    (hκ : 0 ≤ κ) (hk : 0 ≤ k) (u₀ : V) (g : G) (hOne : S u₀ =ᵐ[μe] (1 : (ℝ × ℝ) → ℝ))
    (hG : ∀ᵐ t ∂τ, ∀ v : V, κ*‖v‖^2 ≤ A a b c L σ q t v v+k/2*‖S v‖^2)
    (he : ∀ᵐ t ∂τ, g.val.2 t + A a b c L σ q t (u₀+g.val.1 t) = 0)
    (hCentered : ∀ᵐ t ∂τ, cirClosedEnergyMarginal hν hr j heavy (g.val.1 t) = 0)
    (Q : Θ → Measure ℝ) [∀ t, IsProbabilityMeasure (Q t)]
    (hQ : ∀ t, Q t ≪ volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) :
    ∀ t : Θ, ∃ f : ℝ × ℝ → ℝ, Measurable f ∧
      f =ᵐ[μe] zeroTracePivotTrace hT S g t ∧
      let ρ := ((Q t).prod (gammaMeasure ν rate)).withDensity (fun z => ENNReal.ofReal (1+f z))
      ρ.map Prod.fst = Q t ∧ IsProbabilityMeasure ρ := by
  have hP₀ : ∀ᵐ z ∂μe, 0 ≤ S u₀ z := hOne.mono fun z hz => hz.symm ▸ zero_le_one
  have hPos := (ae_nonneg_cirAffineLocalEvolution hν hr hT ξ j heavy a b c L σ q hκ hk u₀ g hP₀ hG he).1
  have hp (t : Θ) : ∀ᵐ z ∂μe, 0 ≤ 1+zeroTracePivotTrace hT S g t z := by
    let v : Lp ℝ 2 μe := zeroTracePivotTrace hT S g t
    let w : Lp ℝ 2 μe := S u₀
    have ht : ∀ᵐ z ∂μe, 0 ≤ (w+v) z := hPos t
    filter_upwards [ht,hOne,Lp.coeFn_add w v] with z hz h₁ h₂
    have h₃ : (w+v) z = w z+v z := h₂
    have h₄ : w z = 1 := h₁
    exact hz.trans_eq (h₃.trans (congrArg (fun c : ℝ => c+v z) h₄))
  exact exists_cirCenteredTimePivot_probability hν hr j heavy hT g hCentered hp Q hQ

end DufetelleMath.MathematicalFinance
