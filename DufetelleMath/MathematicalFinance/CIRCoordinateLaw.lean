/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.L2HistoryDensity
import DufetelleMath.MathematicalFinance.CIRPriceKernel

/-! A law on the price and factor coordinates with the exact evolution after finite histories. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Analysis

variable {ν rate T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)

variable {Q A C : Path}

local notation "Ω" => (Θ → State)
local notation "evalAt[" t "]" => (fun ω : Ω => ω t)
local notation "start[" h "]" => (⟨0,le_rfl,h⟩ : Θ)

/-- The subprobability after observing any finite history up to s evolves by
the same operator from s onwards. The event at s itself is allowed. -/
def HasCIRHistoryEvolution (Q : Path) (Z : ℝ → ℝ → Op) (P : Measure Ω) : Prop :=
  ∀ (B : Θ → Set State), (∀ i, MeasurableSet (B i)) →
    ∀ (I : Finset Θ) (s : Θ), (∀ i ∈ I, i ≤ s) →
      let R := P.restrict {ω | ∀ i ∈ I, ω i ∈ B i}
      ∃ v : H, (∀ᵐ z ∂μ, 0 ≤ v z) ∧
        R.map evalAt[s] = (law[Q,s]).withDensity (fun z => ENNReal.ofReal (v z)) ∧
        ∀ t : Θ, s ≤ t → R.map evalAt[t] =
          (law[Q,t]).withDensity (fun z => ENNReal.ofReal (Z s.val t.val v z))

include hν hr in
/-- The law of all coordinate observations starts at the physical product law.
Every marginal is absolutely continuous relative to the product reference at that date. -/
theorem IsCIRPricingEvolution.coordinateLaw (hT : 0 ≤ T) {Z : ℝ → ℝ → Op}
    (hq : IsCIRRegularReference ν rate T Q) (h : IsCIRPricingEvolution T ξ Q A C Z) :
    ∃ (K : Θ → Θ → Kernel State State) (P : Measure Ω),
      IsL2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val) K ∧
      IsProbabilityMeasure P ∧
      HasTransitionLaw (fun t => K start[hT] t ∘ₘ law[Q,start[hT]]) K P ∧
      P.map evalAt[start[hT]] = cirPriceGammaLaw ν rate (Q 0) ∧
      (∀ t : Θ, P.map evalAt[t] ≪ law[Q,t]) ∧ HasCIRHistoryEvolution Q Z P := by
  have hf := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr 0 false
  have hp (t : Θ) : IsProbabilityMeasure law[Q,t] := (hq.1 t).2.2
  have hac (t : Θ) : law[Q,t] ≪ μ := by
    rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr 0 _ (hq.1 t).1]
    exact withDensity_absolutelyContinuous _ _
  have ha (t : Θ) : start[hT] ≤ t := t.property.1
  obtain ⟨K,hK⟩ := IsCIRPricingEvolution.transitionKernels hν hr hq h
  obtain ⟨P,hP,hg,hi,hd⟩ := hK.exists_pathLaw ha
  exact ⟨K,P,hK,hP,hg,hi,hd,hK.history_density ha hac
    (fun s t hst => h.1 s.val t.val hst) hg⟩

end DufetelleMath.MathematicalFinance
