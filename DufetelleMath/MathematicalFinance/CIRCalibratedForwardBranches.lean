/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCalibratedForwardMarkets
import DufetelleMath.MathematicalFinance.CIRPathForwardBranches

/-! Identification of every calibrated marginal
in the continuous path laws of the two perturbed branches. -/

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
theorem cirCompensatedGaussian_calibratedForwardMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianFrozenCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, (∀ (t : I) (x : ℝ),
      |cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x| ≤ 1/2) ∧
      HasCIRCalibratedForwardMarkets hν hr n (Nat.le_succ_of_le hn) a ξ
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (1/2) δ (cirGaussianCompensatedPriceDensityAt a b)
      (fun t x => cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x)
      (fun t x => (cirGaussianCompensatedReactionPath (T := T₀) ha.le hb.le) t x) := by
  intro inst₀ inst₁
  obtain ⟨δ,hrho,br⟩ := cirCompensatedGaussian_pathForwardMarkets ha hb hν hr hξ ha₀ hT₀ n hn
  have ha' := ha₀.trans_le (cirCompensatedGaussianFrozenCap_le hb hν hr hξ)
  obtain ⟨U,C,_,_,hjets⟩ := exists_cirGaussianPriceJets ha.le hb.le ν (n+1)
  exact ⟨δ,hrho,HasCIRPathForwardMarkets.calibrated hν hr n (Nat.le_succ_of_le hn) a ξ
    (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
    (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (1/2) δ
    (cirGaussianCompensatedPriceDensityAt a b)
    (fun t x => cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x)
    (fun t x => (cirGaussianCompensatedReactionPath (T := T₀) ha.le hb.le) t x)
    (fun t ht => cirCompensatedGaussian_pricingReference t ht ha hb hν hr hξ ha' hT₀)
    (fun z _ x => (cirConvolvedStationaryPriceDensity_normalized hb.le
      (ProbabilityTheory.gaussianReal (((a*z).toNNReal : ℝ)/2) (a*z).toNNReal)).1 x)
    (fun t ht => cirCompensatedGaussian_movingReference t ht ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ ha' hT₀)
    (fun t => isCIRRegularReference_gaussian hν hr t.val ha hb.le)
    (Q := U) (C₀ := C) (fun σ => (hjets hT₀.le σ).1) (fun σ => (hjets hT₀.le σ).2) br⟩

/-- Only pointwise time continuity is required of the stationary reference.
The price order does not enter the variance threshold. -/
theorem cirPointwiseStationary_calibratedForwardMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRCalibratedForwardMarkets hν hr (s-1) (by omega) a ξ
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ r δ (fun _ => cirStationaryPriceDensity b) ρ (fun _ _ => 0) := by
  intro inst₀ inst₁
  obtain ⟨τ,δ,hτ,hle,br⟩ := cirPointwiseStationary_pathForwardMarkets ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  have hs₀ : s-1+1 = s := by omega
  exact ⟨τ,δ,hτ,hle,HasCIRPathForwardMarkets.calibrated hν hr (s-1) (by omega) a ξ
    (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
    (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ r δ
    (fun _ => cirStationaryPriceDensity b) ρ (fun _ _ => 0)
    (fun t ht' => cirPointwiseStationary_pricingReference t ht' ha hb hν hr hξ hr₀ hr₁ hT₀ ρ
      hρb ha₀ s hρ hρB)
    (fun _ _ => (cirStationaryPriceDensity_positive_and_mass hb.le).1)
    (fun t ht' => cirPointwiseStationary_movingReference t ht' ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ hr₀ hr₁ hT₀ ρ ht hρb ha₀ s hs hM hρ hρB)
    (fun t => isCIRRegularReference_stationary hν hr t.val hb.le)
    (Q := cirStationaryPriceScoreJetBound b (s-1+1)) (C₀ := |ξ * Real.sqrt (a * rate / ν)| * M)
    (fun σ => isCIRBoundedPriceJet_stationaryScore hb.le (s-1+1) σ)
    (fun σ => isCIRBoundedPriceJet_pointwiseCovariance σ ν rate a ξ hT₀.le ρ ht
      (s-1+1) hM (by rw [hs₀]; exact hρ) (by rw [hs₀]; exact hρB)) br⟩

end References

end DufetelleMath.MathematicalFinance
