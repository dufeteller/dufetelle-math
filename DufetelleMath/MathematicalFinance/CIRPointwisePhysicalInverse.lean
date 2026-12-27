/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPointwiseStationaryJetSystem
import DufetelleMath.MathematicalFinance.CIRHigherPhysicalInverseSpace

/-! The physical inverse for pointwise time-continuous correlations in §19.1. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 240000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
local notation "Loc[" w "]" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)
local notation "finite[" h "," k "," w "]" => fun j : ℤ =>
  cirEnergyMeasure_locallyFinite (zero_lt_one.trans h) k (j : ℝ) w

/-- The order-independent cutoff and the physical operator require only continuity
in time at each price. The norm is common to the initial intervals of the horizon. -/
theorem cirPointwiseStationary_higherPhysicalInverse (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirStationaryPointwiseVarianceCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    HasCIRHigherPhysicalInverse hν hr T₀ (s-1) (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) := by
  intro inst₀ inst₁
  exact hasCIRHigherPhysicalInverse_of_system hν hr T₀ (s-1) _
    (cirPointwiseStationaryJetSystem ha hb hν hr hξ hr₀ hr₁ ρ ht hρb ha₀ s hs hM hρ hρB)

end DufetelleMath.MathematicalFinance
