/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPositiveInitialMarkets
import DufetelleMath.MathematicalFinance.CIRLightReferenceFamilies

/-! Nonnegativity of the total physical density on the two analytic market branches. -/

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

/-- The compensated reference gives a nonnegative two-weight
market branch on the entire prescribed horizon. Only the radius of
the market perturbation is reduced. -/
theorem cirCompensatedGaussian_positiveMarketBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianLocalBaseCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ Q C : ℝ, 0 ≤ Q ∧ 0 ≤ C ∧ HasCIRPositiveInitialMarketBranches hν hr n (Nat.le_succ_of_le hn) a
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      Q C (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ := by
  intro inst₀ inst₁
  obtain ⟨Q,C,hQ,hC,hj⟩ := exists_cirGaussianPriceJets ha.le hb.le ν (n+1)
  have hi := cirCompensatedGaussian_higherPhysicalInverse ha hb hν hr hξ
    (ha₀.trans_le (cirCompensatedGaussianLocalBaseCap_le hb hν hr hξ)) T₀ n
  obtain ⟨κ,β,hκ,hβ,hrf⟩ := cirCompensatedGaussian_lightReference ha hb hν hr hξ ha₀ hT₀
  obtain ⟨δ,hδ,hsmall⟩ := exists_cirLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a Q C hκ
  let q := cirGaussianLogScoreJet ha.le hb.le hT₀.le
  let c := cirGaussianCovarianceJet ha.le hb.le hT₀.le ν
  have hsrc {T : ℝ} (ht : 0 ≤ T) : HasCIRReferenceSources hν hr ht n a q c Q C :=
    hasCIRReferenceSources_of_jets hν hr ht n hn a (hj hT₀.le _).1 (hj hT₀.le _).2
  have hs := Nat.le_succ_of_le hn
  have hsol := HasCIRHigherPhysicalInverse.compensatedSmallMarketBranches hν hr n hs a q c Q C
    _ hi (fun ht => hsrc ht) (cirIncrementJetTolerance δ) (cirIncrementJetTolerance_pos hδ)
  exact ⟨Q,C,hQ,hC,HasCIRSmallInitialMarketBranches.positive hν hr n hs a q c Q C _
    false T₀ ξ (fun t => hj hT₀.le (volume.restrict (Ioc 0 t.val))) hκ hβ
    (fun t => hrf t 0) hδ hsmall hsol⟩

/-- With pointwise time continuity of the correlation, a common positive
duration and market ball give an analytic branch of nonnegative total
states. The variance cutoff precedes the choice of the price order. -/
theorem cirPointwiseStationary_positiveMarketBranch (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRPositiveInitialMarketBranches hν hr (s-1) (by omega) a
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirStationaryPriceScoreJetBound b s) (|ξ * Real.sqrt (a * rate / ν)| * M)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ := by
  intro inst₀ inst₁
  have hi := cirPointwiseStationary_higherPhysicalInverse ha hb hν hr hξ hr₀ hr₁ ρ ht hρb
    (ha₀.trans_le (cirPointwiseStationaryLocalBaseCap_le hb hν hr hξ hr₀ hr₁ ρ)) s hs hM hρ hρB
  obtain ⟨κ,β,hκ,hβ,hrf⟩ := cirPointwiseStationary_lightReference ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  have he : s-1+1 = s := by omega
  have hn : 2 ≤ s-1 := by omega
  let Q := cirStationaryPriceScoreJetBound b (s-1+1)
  let C := |ξ * Real.sqrt (a * rate / ν)| * M
  obtain ⟨δ,hδ,hsmall⟩ := exists_cirLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a Q C hκ
  obtain ⟨τ,hτ,ht₀,hsol⟩ := HasCIRHigherPhysicalInverse.stationarySmallMarketBranches hν hr
    hT₀ ρ a ξ hb.le ht (s-1) hn hM (by rw [he]; exact hρ) (by rw [he]; exact hρB) _ hi
    (cirIncrementJetTolerance δ) (cirIncrementJetTolerance_pos hδ)
  have hjet (t : I) :=
    isCIRBoundedPriceJet_pointwiseCovariance (volume.restrict (Ioc 0 t.val)) ν rate a ξ hT₀.le ρ ht
      (s-1+1) hM (by rw [he]; exact hρ) (by rw [he]; exact hρB)
  have hp := HasCIRSmallInitialMarketBranches.positive hν hr (s-1) (Nat.le_succ_of_le hn) a
    (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ) Q C _
    true τ ξ (fun t => ⟨isCIRBoundedPriceJet_stationaryScore hb.le (s-1+1) _,hjet t⟩) hκ hβ
    (fun t => hrf t 0) hδ hsmall hsol
  refine ⟨τ,hτ,ht₀,?_⟩
  simpa only [Q,he] using hp

end DufetelleMath.MathematicalFinance
