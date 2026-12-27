/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialJetLimitSystem
import DufetelleMath.MathematicalFinance.CIRPointwiseCorrelationBudget
import DufetelleMath.MathematicalFinance.CIRPointwiseStationaryJetEquation

/-! The stationary physical system for correlation continuous in time at each price. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate ξ r T₀ : ℝ} (ha : 0 < a) (hb : 1 < b) (hν : 1 < ν) (hr : 0 < rate)
  [lo : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [hi : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "Corr" => C(I,BoundedContinuousFunction ℝ ℝ)
local notation "incl[" t "]" => initialIntervalTimeInclusion (t).property.2

/-- Restrict a pointwise correlation to each initial interval before taking its
two physical time-space multipliers. -/
noncomputable def cirPointwiseStationaryJetFamily (ξ : ℝ) (ρ : I → ℝ → ℝ) :
    ∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val :=
  fun t j => cirPointwiseStationaryJetEquation ha hb.le hν hr ξ j t.property.1 (fun z => ρ (incl[t] z))

/-- The extension is conservative on all correlation paths continuous in uniform norm. -/
theorem cirPointwiseStationaryJetFamily_eq_of_continuous (ξ : ℝ) (ρ : Corr) :
    cirPointwiseStationaryJetFamily ha hb hν hr ξ (fun t x => ρ t x) =
      cirStationaryInitialJetFamily ha hb.le hν hr ξ ρ := by
  funext t j
  exact cirPointwiseStationaryJetEquation_eq_of_continuous ha hb.le hν hr ξ j t.property.1 (ρ.comp incl[t])

/-- The correlation is only assumed time-continuous at each fixed price. -/
theorem cirPointwiseStationaryJetSystem (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirStationaryPointwiseVarianceCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    CIRPhysicalJetSystem hν hr T₀ (s-1) (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) := by
  obtain ⟨c,hc,hm,hd,hsc,hbc⟩ :=
    exists_cirStationaryPointwiseApproximants ρ ht hρb s hs hM hρ hρB
  refine cirStationaryInitialJetSystem_of_limit ha hb.le hν hr hξ hr₀ hr₁
    (cirStationaryPointwiseFirstPriceBudget_nonneg ρ) ha₀.le c hm hd (s-1) hM hsc hbc _ ?_
  intro t j
  exact cirPointwiseStationaryJetEquation_limit ha hb.le hν hr ξ j t.property.1
    (ρ₀ := fun z => ρ (incl[t] z)) (fun i => (c i).comp incl[t])
    (fun i z => hm i (incl[t] z)) (fun z => hc (incl[t] z))

end DufetelleMath.MathematicalFinance
