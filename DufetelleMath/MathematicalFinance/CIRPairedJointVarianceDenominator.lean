/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedMomentExistence
import DufetelleMath.MathematicalFinance.CIRJointVarianceDenominator

/-! Denominator perturbation of a two-weight physical state. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

variable (hT : 0 < T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "γ" => gammaMeasure ν rate
local notation "Z[" n "," j "," k "," u "]" => cirEnergyJetCoord hν hr hT.le false (n+1) k j u

local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}

/-- The additional denominator on the actual two-weight input. Only the light
coordinates through n+1 are used, so no additional heavy derivative is required. -/
theorem exists_cirPairedJointVarianceDenominator (n : ℕ) (hle : T ≤ T₀)
    (e : Θ → State → ℝ) (he : ∀ t, ContDiffOn ℝ ∞ (e t) Pos) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k ≤ n+2, ∀ t x y, 0 < y → ‖iteratedDeriv k (fun r => e t (r,y)) x‖ ≤ C)
    (hc : ∀ k ≤ n+2, ∀ x y, 0 < y → Continuous (fun t => iteratedDeriv k (fun r => e t (r,y)) x))
    (u : cirPairedEnergyJet hν hr hT.le n) :
    let B := cirPairedEnergyJetNorm hν hr hT.le n u
    let R := max 1 (Real.sqrt T₀)*Real.sqrt ((cirEnergyMeasure ν rate 0 false).real univ)
    ∃ U, cirScalarTimeJetNorm (s := n+1) hT.le U ≤ cirMarkedFactorJetBound ν (n+1) C (R+B) ∧
      ∀ (j : ℤ) (t : Θ), ∀ᵐ x : ℝ ∂volume, ((U.val j).val.1 t).val 0 x =
        ∫ y, (rate*y/ν)*e t (x,y)*(1 + (Z[n,j,0,u.val.1]).val.1 t (x,y)) ∂γ := by
  intro B R
  have hn (j : ℤ) (k : Fin (n+1+1)) :=
    (norm_cirEnergyJetCoord_le hν hr hT.le false (n+1) u.val.1 j k).trans
      (le_max_left _ (cirEnergyJetNorm hν hr hT.le true n u.val.2))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hn 0 0)
  exact exists_cirJointVarianceDenominator hν hr hT false (n+1) hle e he hC hb hc
    (fun j k => Z[n,j,k,u.val.1]) hB hn
    (cirWeakEnergyJet_localWeakTests hν hr hT.le false (n+1) u.val.1)
    (cirUniformTimeEnergyFamily_pivot_changeCenter hν hr hT.le false (u.val.1.val.val 0))

end DufetelleMath.MathematicalFinance
