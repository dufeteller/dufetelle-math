/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPricedPerturbedMarkets
import DufetelleMath.MathematicalFinance.CIRFrozenReferenceBands
import DufetelleMath.MathematicalFinance.CIRPositiveMarketBranches

/-! Marked adjoints on both positive branches of the perturbed physical market. -/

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
theorem cirCompensatedGaussian_pricedPerturbedMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianFrozenCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, (∀ (t : I) (x : ℝ),
      |cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x| ≤ 1/2) ∧
      HasCIRPricedPerturbedMarkets hν hr n (Nat.le_succ_of_le hn) a ξ
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (1/2) δ
      (fun t x => (cirGaussianCompensatedReactionPath (T := T₀) ha.le hb.le) t x) := by
  intro inst₀ inst₁
  obtain ⟨Q,C,_,_,hj⟩ := exists_cirGaussianPriceJets ha.le hb.le ν (n+1)
  have hc := ha₀.trans_le (cirCompensatedGaussianFrozenCap_le hb hν hr hξ)
  obtain ⟨κ,β,hκ,hβ,hrf⟩ := cirCompensatedGaussian_lightReference ha hb hν hr hξ hc hT₀
  obtain ⟨ε,he,htol⟩ := exists_cirLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a Q C hκ
  obtain ⟨U,W,k,m,hk,hm,hf⟩ := cirCompensatedGaussian_frozenBands ha hb hν hr hξ hT₀.le hc
  obtain ⟨η,hη,htp⟩ := exists_cirLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a U W hk
  obtain ⟨δ,hrho,br⟩ := cirCompensatedGaussian_perturbedMarkets_le ha hb hν hr hξ ha₀
    hT₀ n hn (lt_min (cirPerturbedSignRadius_pos he) (cirIncrementJetTolerance_pos hη))
  exact ⟨δ,hrho,HasCIRInitialPerturbedMarketsLE.priced hν hr n (Nat.le_succ_of_le hn) a ξ
    _ _ _ false T₀ (1/2) δ (fun t => hj hT₀.le (volume.restrict (Ioc 0 t.val)))
    hκ hβ (fun t => hrf t 0) he htol _ hk hm (hf ((0 : ℤ) : ℝ)) htp
    (fun t => cirCompensatedGaussian_referencePriceBounds t.val ha.le hb.le hT₀.le ν) br⟩

/-- Only pointwise time continuity is required of the stationary reference.
The price order does not enter the variance threshold. -/
theorem cirPointwiseStationary_pricedPerturbedMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRPricedPerturbedMarkets hν hr (s-1) (by omega) a ξ
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ r δ (fun _ _ => 0) := by
  intro inst₀ inst₁
  obtain ⟨κ,β,hκ,hβ,hrf⟩ := cirPointwiseStationary_lightReference ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  have heq : s-1+1 = s := by omega
  let Q := cirStationaryPriceScoreJetBound b (s-1+1)
  let C := |ξ * Real.sqrt (a * rate / ν)| * M
  obtain ⟨ε,he,htol⟩ := exists_cirLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a Q C hκ
  have hc := ha₀.trans_le (cirPointwiseStationaryLocalBaseCap_le hb hν hr hξ hr₀ hr₁ ρ)
  obtain ⟨U,W,k,m,hk,hm,hf⟩ := cirPointwiseStationary_frozenBands ha hb hν hr hξ hr₀ hr₁
    hT₀.le ρ hρb ht ha₀ s hM hρ hρB
  obtain ⟨η,hη,htp⟩ := exists_cirLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a U W hk
  obtain ⟨τ,δ,hτ,hle,br⟩ := cirPointwiseStationary_perturbedMarkets_le ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb hc s hs hM hρ hρB (lt_min (cirPerturbedSignRadius_pos he) (cirIncrementJetTolerance_pos hη))
  have hjet (t : I) :=
    isCIRBoundedPriceJet_pointwiseCovariance (volume.restrict (Ioc 0 t.val)) ν rate a ξ hT₀.le ρ ht
      (s-1+1) hM (by rw [heq]; exact hρ) (by rw [heq]; exact hρB)
  exact ⟨τ,δ,hτ,hle,HasCIRInitialPerturbedMarketsLE.priced hν hr (s-1) (by omega) a ξ
    _ _ _ true τ r δ (fun t => ⟨isCIRBoundedPriceJet_stationaryScore hb.le (s-1+1) _,hjet t⟩)
    hκ hβ (fun t => hrf t 0) he htol _ hk hm (hf ((0 : ℤ) : ℝ)) htp
    (fun t => cirPointwiseStationary_referencePriceBounds t.val ν rate a ξ hb.le hT₀.le
      ρ ht s hM hρ hρB) br⟩

end References

end DufetelleMath.MathematicalFinance
