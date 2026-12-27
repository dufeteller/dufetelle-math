/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarginalPerturbedMarkets
import DufetelleMath.MathematicalFinance.CIRForwardPerturbedBranches

/-! The two analytic branches project to the prescribed scalar market equation. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

section References

open scoped ContDiff
open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
local notation "Loc[" w "]" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)
local notation "finite[" h "," k "," w "]" => fun j : ℤ =>
  cirEnergyMeasure_locallyFinite (zero_lt_one.trans h) k (j : ℝ) w

/-- The compensating correlation keeps its strict bound on the full horizon. -/
theorem cirCompensatedGaussian_marginalPerturbedMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianFrozenCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, (∀ (t : I) (x : ℝ),
      |cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x| ≤ 1/2) ∧
      HasCIRMarginalPerturbedMarkets hν hr n (Nat.le_succ_of_le hn) a ξ
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (1/2) δ (cirGaussianCompensatedPriceDensityAt a b)
      (fun t x => cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x) := by
  intro inst₀ inst₁
  obtain ⟨δ,hrho,br⟩ := cirCompensatedGaussian_forwardPerturbedMarkets ha hb hν hr hξ ha₀ hT₀ n hn
  refine ⟨δ,hrho,HasCIRForwardPerturbedMarkets.marginal hν hr n (Nat.le_succ_of_le hn) a ξ
    (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
    (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (1/2) δ
    (cirGaussianCompensatedPriceDensityAt a b)
    (fun t x => cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x) br⟩

/-- Only pointwise time continuity is required of the stationary reference.
The price order does not enter the variance threshold. -/
theorem cirPointwiseStationary_marginalPerturbedMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRMarginalPerturbedMarkets hν hr (s-1) (by omega) a ξ
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ r δ (fun _ => cirStationaryPriceDensity b) ρ := by
  intro inst₀ inst₁
  obtain ⟨τ,δ,hτ,hle,br⟩ := cirPointwiseStationary_forwardPerturbedMarkets ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  refine ⟨τ,δ,hτ,hle,HasCIRForwardPerturbedMarkets.marginal hν hr (s-1) (by omega) a ξ
    (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
    (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ r δ
    (fun _ => cirStationaryPriceDensity b)
    ρ br⟩

end References

end DufetelleMath.MathematicalFinance
