/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHigherPhysicalInverseSpace
import DufetelleMath.MathematicalFinance.CIRCompensatedJetSystem
import DufetelleMath.MathematicalFinance.CIRStationaryInitialJetPriceOrder

/-! Higher-order causal physical inverses at the two fixed-correlation references of §19.1. -/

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
local notation "Corr" => C(I,BoundedContinuousFunction ℝ ℝ)
local notation "Loc[" w "]" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)
local notation "finite[" h "," k "," w "]" => fun j : ℤ =>
  cirEnergyMeasure_locallyFinite (zero_lt_one.trans h) k (j : ℝ) w

/-- At the compensated reference the same positive cutoff works at every finite order.
The linear solution acts on both normalized fluxes and includes the light rank contribution
in the heavy equation, on every initial interval with one common bound. -/
theorem cirCompensatedGaussian_higherPhysicalInverse (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianHigherPhysicalInverseCap hb.le hν hr hξ)
    (T₀ : ℝ) (n : ℕ) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    HasCIRHigherPhysicalInverse hν hr T₀ n (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) := by
  intro inst₀ inst₁
  exact hasCIRHigherPhysicalInverse_of_system hν hr T₀ n _
    (cirCompensatedJetFamily_system hν hr T₀ ha hb.le hξ ha₀.le n)

/-- At the stationary initial law, with a continuous path of bounded price profiles, the
light and heavy orders are s and s−1. The variance cutoff depends on the first derivative
budget and the correlation margin, independently of s and the higher derivative budget. -/
theorem cirStationaryInitial_higherPhysicalInverse (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (ρ : Corr) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirStationaryInitialVarianceCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t : ℝ → ℝ)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t : ℝ → ℝ) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    HasCIRHigherPhysicalInverse hν hr T₀ (s-1) (cirStationaryInitialJetFamily ha hb.le hν hr ξ ρ) := by
  intro inst₀ inst₁
  exact hasCIRHigherPhysicalInverse_of_system hν hr T₀ (s-1) _
    (cirStationaryInitialJetSystem_of_priceDerivatives ha hb hν hr hξ hr₀ hr₁ ρ hρb ha₀ s hs hM hρ hρB)

end DufetelleMath.MathematicalFinance
