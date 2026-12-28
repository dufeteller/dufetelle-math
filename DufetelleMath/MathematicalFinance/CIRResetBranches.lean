/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCalibratedReset
import DufetelleMath.MathematicalFinance.CIRDiffusionBranches

/-! The two calibrated branches price a non-product reset payoff. -/

open MeasureTheory Set ProbabilityTheory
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

local notation "j₀" => ((0 : ℤ) : ℝ)

/-- The compensating correlation is fixed before the perturbation.
The same law carries the SDE, the forward density and all reset put prices. -/
theorem cirCompensatedGaussian_calibratedReset (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianFrozenCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, 0 < δ ∧ HasCIRCalibratedReset hν hr n a
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (Nat.le_succ_of_le hn) (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (cirIncrementJetTolerance δ)
      (cirGaussianCompensatedPriceDensityAt a b) ξ
      (fun t x => (cirGaussianCompensatedReactionPath (T := T₀) ha.le hb.le) t x) := by
  intro inst₀ inst₁
  have ha' := ha₀.trans_le (cirCompensatedGaussianFrozenCap_le hb hν hr hξ)
  obtain ⟨Q,C,k,β,hk,hβ,hf⟩ := cirCompensatedGaussian_frozenBands ha hb hν hr hξ hT₀.le ha'
  obtain ⟨η,hη,hs⟩ := exists_cirLightTolerance hν hr ξ j₀ a Q C hk
  obtain ⟨δ,hd,hle,hi⟩ := cirCompensatedGaussian_linkedIncrements ha hb hν hr hξ ha' hT₀ n hn hη
  obtain ⟨U,V,_,_,hjets⟩ := exists_cirGaussianPriceJets ha.le hb.le ν (n+1)
  refine ⟨δ,hd,HasCIRCalibratedDiffusions.reset hν hr n a _ _ _ _ false T₀
    (cirGaussianCompensatedPriceDensityAt a b) ξ _ hk hβ (hf j₀)
    (IsCIRLightTolerance.mono hν hr ξ j₀ hs hle)
    (fun t => isCIRRegularReference_gaussian hν hr t.val ha hb.le) ?_⟩
  exact HasCIRInitialLinkedIncrements.diffusions hν hr n a _ _ _ _ false T₀
    (cirGaussianCompensatedPriceDensityAt a b) ξ _ hk hβ (hf j₀)
    (IsCIRLightTolerance.mono hν hr ξ j₀ hs hle)
    (U := U) (V := V) (fun t => hjets hT₀.le (volume.restrict (Ioc 0 t.val)))
    (fun t ht => cirCompensatedGaussian_movingReference t ht ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ ha' hT₀)
    (fun t => isCIRRegularReference_gaussian hν hr t.val ha hb.le)
    (fun t x => by
      let v := (a*t).toNNReal
      exact (cirConvolvedStationaryPriceDensity_normalized hb.le (gaussianReal ((v : ℝ)/2) v)).1 x)
    (fun t ht => cirCompensatedGaussian_pricingReference t ht ha hb hν hr hξ ha' hT₀)
    (cirGaussianCovarianceJet_value_bounds ha.le hb.le hT₀.le ν) ha hξ
    (fun t ht => cirCompensatedGaussian_frozenCorrelation hb hν hr hξ ha ha₀ hT₀.le ht.le t.prop.2)
    hi

/-- Under the prescribed pointwise continuous correlation, on an order-dependent
positive duration, the reset put has a price adjoint and a quadratic bound.
The variance threshold is independent of the order. -/
theorem cirPointwiseStationary_calibratedReset (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirPointwiseStationaryLocalBaseCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ 0 < δ ∧ HasCIRCalibratedReset hν hr (s-1) a
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (by omega) (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ (cirIncrementJetTolerance δ)
      (fun _ => cirStationaryPriceDensity b) ξ (fun _ _ => 0) := by
  intro inst₀ inst₁
  obtain ⟨Q,C,k,β,hk,hβ,hf⟩ := cirPointwiseStationary_frozenBands ha hb hν hr hξ hr₀ hr₁
    hT₀.le ρ hρb ht ha₀ s hM hρ hρB
  obtain ⟨η,hη,hsmall⟩ := exists_cirLightTolerance hν hr ξ j₀ a Q C hk
  obtain ⟨τ,δ,hτ,hτ₀,hd,hle,hi⟩ := cirPointwiseStationary_linkedIncrements ha hb hν hr hξ hr₀ hr₁
    hT₀ ρ ht hρb ha₀ s hs hM hρ hρB hη
  have hs₀ : s-1+1 = s := by omega
  have hjet (t : I) :=
    isCIRBoundedPriceJet_pointwiseCovariance (volume.restrict (Ioc 0 t.val)) ν rate a ξ hT₀.le ρ ht
      (s-1+1) hM (by rw [hs₀]; exact hρ) (by rw [hs₀]; exact hρB)
  refine ⟨τ,δ,hτ,hτ₀,hd,HasCIRCalibratedDiffusions.reset hν hr (s-1) a _ _ _ _ true τ
    (fun _ => cirStationaryPriceDensity b) ξ _ hk hβ (hf j₀)
    (IsCIRLightTolerance.mono hν hr ξ j₀ hsmall hle)
    (fun t => isCIRRegularReference_stationary hν hr t.val hb.le) ?_⟩
  exact HasCIRInitialLinkedIncrements.diffusions hν hr (s-1) a _ _ _ _ true τ
    (fun _ => cirStationaryPriceDensity b) ξ _ hk hβ (hf j₀)
    (IsCIRLightTolerance.mono hν hr ξ j₀ hsmall hle)
    (U := cirStationaryPriceScoreJetBound b (s-1+1)) (V := |ξ * Real.sqrt (a * rate / ν)| * M)
    (fun t => ⟨isCIRBoundedPriceJet_stationaryScore hb.le (s-1+1) _,hjet t⟩)
    (fun t ht' => cirPointwiseStationary_movingReference t ht' ((0 : ℤ) : ℝ) Int.cast_zero
      ha hb hν hr hξ hr₀ hr₁ hT₀ ρ ht hρb ha₀ s hs hM hρ hρB)
    (fun t => isCIRRegularReference_stationary hν hr t.val hb.le)
    (fun _ => (cirStationaryPriceDensity_positive_and_mass hb.le).1)
    (fun t ht' => cirPointwiseStationary_pricingReference t ht' ha hb hν hr hξ hr₀ hr₁
      hT₀ ρ hρb ha₀ s hρ hρB)
    (cirPointwiseCovarianceJet_value_bounds ν rate a ξ hT₀.le ρ ht s hM hρ hρB) ha hξ
    (fun t ht' => cirPointwiseStationary_frozenCorrelation ν rate a ξ hT₀.le ht'.le t.prop.2
      hr₀ hr₁ ρ ht hρb s hρ hρB) hi

end DufetelleMath.MathematicalFinance
