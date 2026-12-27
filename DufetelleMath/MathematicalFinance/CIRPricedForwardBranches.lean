/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPricedForwardMarkets
import DufetelleMath.MathematicalFinance.CIRPricedPerturbedBranches
import DufetelleMath.MathematicalFinance.CIRMassMarketBranches
import DufetelleMath.MathematicalFinance.CIRGeneratorPerturbedBranches
import DufetelleMath.MathematicalFinance.CIRMovingLightFamilies

/-! Physical and projected weak equations on both branches with the same marked adjoint. -/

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
theorem cirCompensatedGaussian_pricedForwardMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianFrozenCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, (∀ (t : I) (x : ℝ),
      |cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x| ≤ 1/2) ∧
      HasCIRPricedForwardMarkets hν hr n (Nat.le_succ_of_le hn) a ξ
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (1/2) δ (cirGaussianCompensatedPriceDensityAt a b)
      (fun t x => cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x)
      (fun t x => (cirGaussianCompensatedReactionPath (T := T₀) ha.le hb.le) t x) := by
  intro inst₀ inst₁
  obtain ⟨δ,hrho,br⟩ := cirCompensatedGaussian_pricedPerturbedMarkets ha hb hν hr hξ ha₀ hT₀ n hn
  have ha' := ha₀.trans_le (cirCompensatedGaussianFrozenCap_le hb hν hr hξ)
  obtain ⟨U,V,_,_,hjets⟩ := exists_cirGaussianPriceJets ha.le hb.le ν (n+1)
  refine ⟨δ,hrho,HasCIRPricedPerturbedMarkets.forward hν hr n (Nat.le_succ_of_le hn) a ξ
    (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
    (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (1/2) δ
    (cirGaussianCompensatedPriceDensityAt a b)
    (fun t x => cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x)
    (fun t x => (cirGaussianCompensatedReactionPath (T := T₀) ha.le hb.le) t x) ha
    (Q := U) (C := V) (fun t => hjets hT₀.le (volume.restrict (Ioc 0 t.val)))
    (fun t ht => cirCompensatedGaussian_movingReference t ht ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ ha' hT₀)
    (fun t => isCIRRegularReference_gaussian hν hr t.val ha hb.le)
    (fun t => isCIRProbabilityReference_gaussian hν hr hb.le (a*t.val).toNNReal)
    (fun t ht => cirCompensatedJetEquation_massBalance ha hb.le hν hr ξ ht
      ((0 : ℤ) : ℝ) Int.cast_zero)
    (cirGaussianCovarianceJet_value_bounds ha.le hb.le hT₀.le ν) ?_ br⟩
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
theorem cirPointwiseStationary_pricedForwardMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRPricedForwardMarkets hν hr (s-1) (by omega) a ξ
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ r δ (fun _ => cirStationaryPriceDensity b) ρ (fun _ _ => 0) := by
  intro inst₀ inst₁
  obtain ⟨τ,δ,hτ,hle,br⟩ := cirPointwiseStationary_pricedPerturbedMarkets ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  have hs₀ : s-1+1 = s := by omega
  have hjet (t : I) :=
    isCIRBoundedPriceJet_pointwiseCovariance (volume.restrict (Ioc 0 t.val)) ν rate a ξ hT₀.le ρ ht
      (s-1+1) hM (by rw [hs₀]; exact hρ) (by rw [hs₀]; exact hρB)
  refine ⟨τ,δ,hτ,hle,HasCIRPricedPerturbedMarkets.forward hν hr (s-1) (by omega) a ξ
    (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
    (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ r δ
    (fun _ => cirStationaryPriceDensity b)
    ρ (fun _ _ => 0) ha (Q := cirStationaryPriceScoreJetBound b (s-1+1)) (C := |ξ * Real.sqrt (a * rate / ν)| * M)
    (fun t => ⟨isCIRBoundedPriceJet_stationaryScore hb.le (s-1+1) _,hjet t⟩)
    (fun t ht' => cirPointwiseStationary_movingReference t ht' ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ hr₀ hr₁ hT₀ ρ ht hρb ha₀ s hs hM hρ hρB)
    (fun t => isCIRRegularReference_stationary hν hr t.val hb.le)
    (fun _ => isCIRProbabilityReference_stationary hν hr hb.le) ?_
    (cirPointwiseCovarianceJet_value_bounds ν rate a ξ hT₀.le ρ ht s hM hρ hρB) ?_ br⟩
  · intro T hT
    let incl := initialIntervalTimeInclusion T.prop.2
    exact cirPointwiseStationaryJetEquation_massBalance ha hb.le hν hr ξ hT ((0 : ℤ) : ℝ)
      Int.cast_zero (fun z => ρ (incl z)) (fun z => hρb (incl z))
      (fun x => (ht x).comp incl.continuous) s hs hM
      (fun k hk z => hρ k hk (incl z)) (fun k hk z => hρB k hk (incl z))
  intro t x
  refine ⟨hρb t x,?_⟩
  rw [cirPointwiseCovarianceJet_zero,clampTimeInterval_apply_of_mem hT₀.le t.prop,Subtype.eta]
  ring

end References

end DufetelleMath.MathematicalFinance
