/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetLimit
import DufetelleMath.MathematicalFinance.CIRPhysicalJetLimitEstimates
import DufetelleMath.MathematicalFinance.CIRStationaryInitialJetSystem

/-! Uniform two-weight bounds for the limit of stationary physical equations. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate ξ r R₀ T₀ : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate)
  [lo : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [hi : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "Corr" => C(I,BoundedContinuousFunction ℝ ℝ)
local notation "incl[" t "]" => initialIntervalTimeInclusion (t).property.2

/-- All four properties of the physical system pass to simultaneous limits of
stationary references with the same coefficient budgets. -/
theorem cirStationaryInitialJetSystem_of_limit (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hR₀ : 0 ≤ R₀)
    (ha₀ : a ≤ cirStationaryInitialHigherPhysicalInverseCap hb hν hr hξ hr₀ hr₁ hR₀)
    (ρ : ℕ → Corr) (hρb : ∀ i t x, |ρ i t x| ≤ r)
    (hρd : ∀ i t x, |ρ i t x| + |deriv (ρ i t) x| ≤ R₀)
    (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ i t, ContDiff ℝ (n+3 : ℕ) (ρ i t : ℝ → ℝ))
    (hρB : ∀ i k, k ≤ n+3 → ∀ t x, ‖iteratedDeriv k (ρ i t : ℝ → ℝ) x‖ ≤ M)
    (P : ∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
    (h : ∀ t j, PairedGraphLimit
      (fun i => cirStationaryInitialJetFamily ha hb hν hr ξ (ρ i) t j) (P t j)) :
    CIRPhysicalJetSystem hν hr T₀ n P := by
  let A (i : ℕ) := cirStationaryInitialJetFamily ha hb hν hr ξ (ρ i)
  let c (i : ℕ) (t : I) := (ρ i).comp incl[t]
  have hρ₁ (i : ℕ) (t : I) : ContDiff ℝ 1 (ρ i t : ℝ → ℝ) :=
    (hρ i t).of_le (by exact_mod_cast (show 1 ≤ n+3 by omega))
  have H' := exists_cirStationaryInitialJetResolution ha hb hν hr hξ hr₀ hr₁ hR₀ T₀ ha₀
  refine H'.elim fun B₀ b₀ => b₀.elim fun B₁ b₁ => ?_
  have h₀ := b₁.1
  have h₁ := b₁.2.1
  let R (i : ℕ) (t : I) (j : ℤ) : CIRPhysicalJetResolution hν hr (A i t j) B₀ B₁ :=
    Classical.choice (b₁.2.2 (j : ℝ) t.property.1 t.property.2 (c i t)
      (fun z => hρ₁ i (incl[t] z)) (fun z => hρb i (incl[t] z)) (fun z => hρd i (incl[t] z)))
  have hs (i : ℕ) := cirStationaryInitialJetSystem ha hb hν hr hξ hr₀ hr₁ hR₀ ha₀
    (ρ i) (hρb i) (hρd i) n hM (hρ i) (hρB i)
  refine ⟨⟨B₀,B₁,h₀,h₁,?_⟩,?_,?_,?_⟩
  · intro t j
    exact nonempty_cirPhysicalJetResolution_of_limit hν hr (h t j) h₀ h₁ (fun i => R i t j)
  · intro t
    exact cirPhysicalJetCentered_of_limit hν hr (A := fun i => A i t) (h t)
      (fun i => R i t) (fun i => (hs i).2.1 t)
  · intro t T htT j
    exact cirPhysicalJetCausal_of_limit hν hr htT (h T j) (h t j)
      (fun i => R i T j) (fun i => R i t j) (fun i => (hs i).2.2.1 t T htT j)
  · refine cirPhysicalJetEstimates_of_limit hν hr (fun p : I × ℤ => (p.2 : ℝ))
      (fun p => p.1.val) n (fun i p => A i p.1 p.2) (fun p => P p.1 p.2)
      (fun p => h p.1 p.2) h₀ h₁ (fun i p => R i p.1 p.2) ?_
    exact cirStationaryInitialJetEquation_estimates hν hr (fun p : ℕ × I × ℤ => (p.2.2 : ℝ))
      (fun p => p.2.1.val) ha hb ξ (fun p => p.2.1.property.1) (fun p => c p.1 p.2.1) n hM
      (fun p z => hρ p.1 (incl[p.2.1] z)) (fun p k hk z => hρB p.1 k hk (incl[p.2.1] z))

end DufetelleMath.MathematicalFinance
