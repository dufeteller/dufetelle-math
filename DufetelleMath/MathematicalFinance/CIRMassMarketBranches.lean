/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProbabilityInitialMarkets
import DufetelleMath.MathematicalFinance.CIRPositiveMarketBranches
import DufetelleMath.MathematicalFinance.CIRMassReferences

/-! Unit mass of the physical solutions on both analytic market branches. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
local notation "Loc[" w "]" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)
local notation "finite[" h "," k "," w "]" => fun j : ℤ =>
  cirEnergyMeasure_locallyFinite (zero_lt_one.trans h) k (j : ℝ) w

/-- The compensated reference gives a probability-valued two-weight
market branch on the entire prescribed horizon. Only the radius of
the market perturbation is reduced. -/
theorem cirCompensatedGaussian_probabilityMarketBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ Q C : ℝ, 0 ≤ Q ∧ 0 ≤ C ∧ HasCIRProbabilityInitialMarketBranches hν hr n (Nat.le_succ_of_le hn) a
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      Q C (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (cirGaussianCompensatedPriceDensityAt a b) := by
  let _ : Loc[false] := finite[hν,hr,false]
  let _ : Loc[true] := finite[hν,hr,true]
  have hb₀ := cirCompensatedGaussian_positiveMarketBranch ha hb hν hr hξ ha₀ hT₀ n hn
  refine hb₀.elim fun Q hQ => hQ.elim fun C hC => ⟨Q,C,hC.1,hC.2.1,?_⟩
  refine HasCIRPositiveInitialMarketBranches.probability hν hr n (Nat.le_succ_of_le hn) a
    (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
    Q C (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀
    (cirGaussianCompensatedPriceDensityAt a b) ?_ ?_ hC.2.2
  · exact fun t => isCIRProbabilityReference_gaussian hν hr hb.le (a*t.val).toNNReal
  exact fun t ht => cirCompensatedJetEquation_massBalance ha hb.le hν hr ξ ht
    ((0 : ℤ) : ℝ) Int.cast_zero

/-- With pointwise time continuity of the correlation, a common positive
duration and market ball give an analytic branch of probability-valued
states. The variance cutoff precedes the choice of the price order. -/
theorem cirPointwiseStationary_probabilityMarketBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRProbabilityInitialMarketBranches hν hr (s-1) (by omega) a
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirStationaryPriceScoreJetBound b s) (|ξ * Real.sqrt (a * rate / ν)| * M)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ (fun _ => cirStationaryPriceDensity b) := by
  let _ : Loc[false] := finite[hν,hr,false]
  let _ : Loc[true] := finite[hν,hr,true]
  have hb₀ := cirPointwiseStationary_positiveMarketBranch ha hb hν hr hξ hr₀ hr₁ hT₀ ρ ht hρb
    ha₀ s hs hM hρ hρB
  refine hb₀.elim fun τ h => ⟨τ,h.1,h.2.1,?_⟩
  refine HasCIRPositiveInitialMarketBranches.probability hν hr (s-1) (by omega) a
    (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
    (cirStationaryPriceScoreJetBound b s) (|ξ * Real.sqrt (a * rate / ν)| * M)
    (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ
    (fun _ => cirStationaryPriceDensity b) (fun _ => isCIRProbabilityReference_stationary hν hr hb.le)
    ?_ h.2.2
  intro T hT
  let incl := initialIntervalTimeInclusion T.prop.2
  exact cirPointwiseStationaryJetEquation_massBalance ha hb.le hν hr ξ hT ((0 : ℤ) : ℝ)
    Int.cast_zero (fun z => ρ (incl z)) (fun z => hρb (incl z))
    (fun x => (ht x).comp incl.continuous) s hs hM
    (fun k hk z => hρ k hk (incl z)) (fun k hk z => hρB k hk (incl z))

end DufetelleMath.MathematicalFinance
