/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGeneratorPerturbedMarkets
import DufetelleMath.MathematicalFinance.CIRProjectedPerturbedBranches
import DufetelleMath.MathematicalFinance.CIRCovarianceValueBounds

/-! Physical coefficients of the full generator on both perturbed branches. -/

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
theorem cirCompensatedGaussian_generatorPerturbedMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianFrozenCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, (∀ (t : I) (x : ℝ),
      |cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x| ≤ 1/2) ∧
      HasCIRGeneratorPerturbedMarkets hν hr n (Nat.le_succ_of_le hn) a ξ
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (1/2) δ (cirGaussianCompensatedPriceDensityAt a b)
      (fun t x => cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x) := by
  intro inst₀ inst₁
  obtain ⟨δ,hrho,br⟩ := cirCompensatedGaussian_projectedPerturbedMarkets ha hb hν hr hξ ha₀ hT₀ n hn
  refine ⟨δ,hrho,HasCIRProjectedPerturbedMarkets.generator hν hr n (Nat.le_succ_of_le hn) a ξ
    (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
    (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (1/2) δ
    (cirGaussianCompensatedPriceDensityAt a b)
    (fun t x => cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x)
    ha (cirGaussianCovarianceJet_value_bounds ha.le hb.le hT₀.le ν) ?_ br⟩
  intro t x
  refine ⟨hrho t x,?_⟩
  rw [cirGaussianCovarianceJet_zero ha hb.le hT₀.le (zero_lt_one.trans hν) hr hξ,projIcc_val]
  let ρ := cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate)
  change (Real.sqrt a*ξ*Real.sqrt (rate/ν))*ρ t x = _
  rw [mul_div_assoc,Real.sqrt_mul ha.le]
  change _ = ξ * (Real.sqrt a * Real.sqrt (rate/ν)) * ρ t x
  ring

/-- Only pointwise time continuity is required of the stationary reference.
The price order does not enter the variance threshold. -/
theorem cirPointwiseStationary_generatorPerturbedMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRGeneratorPerturbedMarkets hν hr (s-1) (by omega) a ξ
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ r δ (fun _ => cirStationaryPriceDensity b) ρ := by
  intro inst₀ inst₁
  obtain ⟨τ,δ,hτ,hle,br⟩ := cirPointwiseStationary_projectedPerturbedMarkets ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  refine ⟨τ,δ,hτ,hle,HasCIRProjectedPerturbedMarkets.generator hν hr (s-1) (by omega) a ξ
    (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
    (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ r δ
    (fun _ => cirStationaryPriceDensity b)
    ρ ha (cirPointwiseCovarianceJet_value_bounds ν rate a ξ hT₀.le ρ ht s hM hρ hρB) ?_ br⟩
  intro t x
  refine ⟨hρb t x,?_⟩
  rw [cirPointwiseCovarianceJet_zero,clampTimeInterval_apply_of_mem hT₀.le t.prop,Subtype.eta]
  ring

end References

end DufetelleMath.MathematicalFinance
