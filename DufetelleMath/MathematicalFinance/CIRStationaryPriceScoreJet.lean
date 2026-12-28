/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSourceCoefficients
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceDensity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Classical coefficient jets of the physical stationary price score on arbitrary
time measures. The bounds depend only on the decay parameter and the order. -/

open Filter MeasureTheory

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

/-- The spatial derivatives of the logarithmic derivative of the normalized
stationary reference price. -/
noncomputable def cirStationaryPriceScoreJet (b : ℝ) (d : ℕ) (_t x : ℝ) : ℝ :=
  iteratedDeriv d (fun y => deriv (cirStationaryPriceDensity b) y / cirStationaryPriceDensity b y) x

theorem cirStationaryPriceScoreJet_zero (b t x : ℝ) :
    cirStationaryPriceScoreJet b 0 t x =
      deriv (cirStationaryPriceDensity b) x / cirStationaryPriceDensity b x := by
  rw [cirStationaryPriceScoreJet,iteratedDeriv_zero]

/-- Every derivative is the corresponding band-score derivative at center
zero, with the original decay factor. -/
theorem cirStationaryPriceScoreJet_eq_band {b : ℝ} (hb : 1 ≤ b) (d : ℕ) (t x : ℝ) :
    cirStationaryPriceScoreJet b d t x = b * iteratedDeriv d (cirPriceBandScore 0) x := by
  have he : (fun y => deriv (cirStationaryPriceDensity b) y / cirStationaryPriceDensity b y) =
      fun y => b * cirPriceBandScore 0 y := funext (deriv_cirStationaryPriceDensity_div hb)
  rw [cirStationaryPriceScoreJet,he,iteratedDeriv_const_mul_field]

/-- One spatial constant controls all the prescribed orders at every horizon. -/
noncomputable def cirStationaryPriceScoreJetBound (b : ℝ) (n : ℕ) : ℝ :=
  |b| * (exists_norm_iteratedDeriv_cirPriceBandScore_le n).choose

private theorem scoreBandJet (n : ℕ) (τ : Measure ℝ) :
    IsCIRBoundedPriceJet τ (fun d _t => iteratedDeriv d (cirPriceBandScore 0)) n
      (exists_norm_iteratedDeriv_cirPriceBandScore_le n).choose := by
  have h := (exists_norm_iteratedDeriv_cirPriceBandScore_le n).choose_spec
  have hs := contDiff_cirPriceBandScore 0
  refine ⟨h.1,fun d _ => (hs.continuous_iteratedDeriv d le_top).measurable.comp measurable_snd,
    ae_of_all _ ?_,ae_of_all _ ?_⟩
  · intro _ d hd x
    exact (Real.norm_eq_abs _).symm.trans_le (h.2 d hd 0 x)
  · intro _ d _ x
    rw [iteratedDeriv_succ]
    exact (hs.differentiable_iteratedDeriv d (by simp) x).hasDerivAt

/-- The physical score supplies a bounded classical price jet at any finite
order, uniformly over all time measures, including a zero-length interval. -/
theorem isCIRBoundedPriceJet_stationaryScore {b : ℝ} (hb : 1 ≤ b) (n : ℕ) (τ : Measure ℝ) :
    IsCIRBoundedPriceJet τ (cirStationaryPriceScoreJet b) n (cirStationaryPriceScoreJetBound b n) := by
  have he : cirStationaryPriceScoreJet b =
      fun d _t x => b * iteratedDeriv d (cirPriceBandScore 0) x :=
    funext fun d => funext fun t => funext (cirStationaryPriceScoreJet_eq_band hb d t)
  rw [he]
  exact (scoreBandJet n τ).const_mul b

/-- The horizontal value coefficient inherits the same time-independent score budget. -/
theorem isCIRBoundedPriceJet_stationaryPriceValue {b : ℝ} (hb : 1 ≤ b) (n : ℕ)
    (τ : Measure ℝ) (a : ℝ) :
    IsCIRBoundedPriceJet τ (cirPriceSourceValueJet a (cirStationaryPriceScoreJet b)) n
      (|a| * (1 + cirStationaryPriceScoreJetBound b n)) :=
  isCIRBoundedPriceJet_priceValue a (isCIRBoundedPriceJet_stationaryScore hb n τ)

/-- The vertical value coefficient needs one extra order only on the
covariance coefficient. -/
theorem isCIRBoundedPriceJet_stationaryCovarianceValue {b : ℝ} (hb : 1 ≤ b) {n : ℕ}
    {τ : Measure ℝ} {c : ℕ → ℝ → ℝ → ℝ} {C : ℝ} (hc : IsCIRBoundedPriceJet τ c (n+1) C) :
    IsCIRBoundedPriceJet τ (cirCovarianceSourceValueJet c (cirStationaryPriceScoreJet b)) n
      (C + (2 : ℝ)^n * (C * cirStationaryPriceScoreJetBound b n)) :=
  isCIRBoundedPriceJet_covarianceValue hc (isCIRBoundedPriceJet_stationaryScore hb n τ)

end DufetelleMath.MathematicalFinance
