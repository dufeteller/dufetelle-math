/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetSystem
import DufetelleMath.MathematicalFinance.CIRStationaryInitialJetResolution
import DufetelleMath.MathematicalFinance.CIRStationaryInitialJetEstimates
import DufetelleMath.MathematicalFinance.CIRStationaryInitialJetCenters

/-! Simultaneous stationary graph equations at every price center and every initial horizon. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 330000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate ξ r R₀ T₀ : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "Corr" => C(I,BoundedContinuousFunction ℝ ℝ)
local notation "incl[" t "]" => initialIntervalTimeInclusion (t).property.2

/-- All restrictions of one correlation path, in the stationary physical equations. -/
noncomputable def cirStationaryInitialJetFamily (ξ : ℝ) (ρ : Corr) :
    ∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val :=
  fun t j => cirStationaryInitialJetEquation ha hb hν hr ξ j t.property.1 (ρ.comp incl[t])

/-- The order-one budget controls the variance threshold. The higher derivative budget
only enters the estimates for the chosen order. -/
theorem cirStationaryInitialJetSystem (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hR₀ : 0 ≤ R₀)
    (ha₀ : a ≤ cirStationaryInitialHigherPhysicalInverseCap hb hν hr hξ hr₀ hr₁ hR₀)
    (ρ : Corr) (hρb : ∀ t x, |ρ t x| ≤ r)
    (hρd : ∀ t x, |ρ t x| + |deriv (ρ t) x| ≤ R₀)
    (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ t, ContDiff ℝ (n+3 : ℕ) (ρ t : ℝ → ℝ))
    (hρB : ∀ k ≤ n+3, ∀ t x, ‖iteratedDeriv k (ρ t : ℝ → ℝ) x‖ ≤ M) :
    CIRPhysicalJetSystem hν hr T₀ n (cirStationaryInitialJetFamily ha hb hν hr ξ ρ) := by
  let c (t : I) := ρ.comp incl[t]
  have hρ₁ (t : I) : ContDiff ℝ 1 (ρ t : ℝ → ℝ) :=
    (hρ t).of_le (by exact_mod_cast (show 1 ≤ n+3 by omega))
  refine ⟨?_,?_,?_,?_⟩
  · have H := exists_cirStationaryInitialJetResolution ha hb hν hr hξ hr₀ hr₁ hR₀ T₀ ha₀
    refine H.elim fun B₀ h => h.elim fun B₁ h' => ⟨B₀,B₁,h'.1,h'.2.1,?_⟩
    intro t j
    exact h'.2.2 (j : ℝ) t.property.1 t.property.2 (c t)
      (fun z => hρ₁ (incl[t] z)) (fun z => hρb (incl[t] z)) (fun z => hρd (incl[t] z))
  · exact fun t => cirStationaryInitialJetEquation_centered hν hr ha hb ξ t.property.1 (c t)
  · intro t T htT j
    exact cirStationaryInitialJetEquation_causal hν hr j htT ha hb ξ t.property.1 (c T) (c t) rfl
  · exact cirStationaryInitialJetEquation_estimates hν hr (fun p : I × ℤ => (p.2 : ℝ))
      (fun p => p.1.val) ha hb ξ (fun p => p.1.property.1) (fun p => c p.1) n hM
      (fun p z => hρ (incl[p.1] z)) (fun p k hk z => hρB k hk (incl[p.1] z))

end DufetelleMath.MathematicalFinance
