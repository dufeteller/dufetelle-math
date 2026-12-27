/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPositiveProfile
import DufetelleMath.MathematicalFinance.CIRInteriorForwardBranches

/-! The two perturbed analytic markets of Corollary 19.2, with common
radii for the pricing law and the positive-factor profile on every initial
interval. The extra conditions on variance occur only in that profile. -/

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

/-- Each initial interval has the original price and gamma entrance and
uses the coefficient radius supplied by the corresponding pricing theorem. -/
def HasCIRInitialPositiveProfiles (n : ℕ) (b ν rate ξ r δ : ℝ)
    (ρ : I → ℝ → ℝ) : Prop :=
  ∀ t : I, HasCIRPerturbedPositiveProfile n b ν rate ξ r δ
    (fun s => ρ (initialIntervalTimeInclusion t.prop.2 s))

theorem IsCIRPerturbedCoefficientBall.initialProfiles
    {δ : ℝ} (h : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ)
    (hb : 1 < b) (hν : 1 < ν) (hr : 0 < rate) (hr₀ : 0 ≤ r)
    (n : ℕ) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x))
    (hx : ∀ t, Measurable (ρ t)) (hρb : ∀ t x, |ρ t x| ≤ r) :
    HasCIRInitialPositiveProfiles n b ν rate ξ r δ ρ := by
  intro t
  let i := initialIntervalTimeInclusion t.prop.2
  exact h.positiveProfile t.prop.1 hb (zero_lt_one.trans hν) hr hr₀ n (fun z => ρ (i z))
    (measurable_uncurry_of_continuous_of_measurable (u := fun z => ρ (i z))
      (fun x => (ht x).comp i.continuous) (fun z => hx (i z))) (fun z => hρb (i z))

/-- The compensating correlation keeps its strict bound on the full horizon. -/
theorem cirCompensatedGaussian_positiveFactorMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianFrozenCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, (∀ (t : I) (x : ℝ),
      |cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x| ≤ 1/2) ∧
      HasCIRInitialPositiveProfiles (n+1) b ν rate ξ (1/2) δ
        (fun t x => cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x) ∧
      HasCIRInteriorForwardMarkets hν hr n (Nat.le_succ_of_le hn) a ξ
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (1/2) δ (cirGaussianCompensatedPriceDensityAt a b)
      (fun t x => cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x)
      (fun t x => (cirGaussianCompensatedReactionPath (T := T₀) ha.le hb.le) t x) := by
  intro inst₀ inst₁
  obtain ⟨δ,hrho,br⟩ := cirCompensatedGaussian_interiorForwardMarkets ha hb hν hr hξ ha₀ hT₀ n hn
  let ρ := cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate)
  exact ⟨δ,hrho,br.1.initialProfiles hb hν hr (by norm_num) (n+1) (fun t x => ρ t x)
    (fun _ => ρ.continuous.eval continuous_const) (fun t => (ρ t).continuous.measurable) hrho,br⟩

/-- Only pointwise time continuity is required of the stationary reference.
The price order does not enter the variance threshold. -/
theorem cirPointwiseStationary_positiveFactorMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧
      HasCIRInitialPositiveProfiles (s-1+1) b ν rate ξ r δ ρ ∧
      HasCIRInteriorForwardMarkets hν hr (s-1) (by omega) a ξ
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ r δ (fun _ => cirStationaryPriceDensity b) ρ (fun _ _ => 0) := by
  intro inst₀ inst₁
  obtain ⟨τ,δ,hτ,hle,br⟩ := cirPointwiseStationary_interiorForwardMarkets ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  have hx (t : I) : Measurable (ρ t) := by
    simpa only [iteratedDeriv_zero] using (hρ 0 (by omega) t).continuous.measurable
  exact ⟨τ,δ,hτ,hle,br.1.initialProfiles hb hν hr hr₀ (s-1+1) ρ ht hx hρb,br⟩

end References

end DufetelleMath.MathematicalFinance
