/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMassProbability
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianProductLaw

/-! Reference product probabilities and the initial value of a relative law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate b : ℝ}

/-- The reference log-price and factor at one date. -/
noncomputable def cirPriceGammaLaw (ν rate : ℝ) (p : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.withDensity (ENNReal.ofReal ∘ p)).prod (gammaMeasure ν rate)

/-- Density and normalization of the physical reference. -/
def IsCIRProbabilityReference (ν rate : ℝ) (p : ℝ → ℝ) : Prop :=
  Measurable p ∧ (∀ x, 0 ≤ p x) ∧ IsProbabilityMeasure (cirPriceGammaLaw ν rate p)

variable (hν : 1 < ν) (hr : 0 < rate)

include hν hr

theorem isCIRProbabilityReference_stationary (hb : 1 ≤ b) :
    IsCIRProbabilityReference ν rate (cirStationaryPriceDensity b) := by
  let _ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  let _ := isProbabilityMeasure_cirStationaryInitialPriceLaw hb
  exact ⟨(contDiff_cirStationaryPriceDensity b).continuous.measurable,
    fun x => ((cirStationaryPriceDensity_positive_and_mass hb).1 x).le,
    inferInstanceAs (IsProbabilityMeasure
      ((cirStationaryInitialPriceLaw b).prod (gammaMeasure ν rate)))⟩

theorem isCIRProbabilityReference_gaussian (hb : 1 ≤ b) (v : ℝ≥0) :
    IsCIRProbabilityReference ν rate (cirGaussianCompensatedPriceDensity b v) := by
  let _ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  let _ := isProbabilityMeasure_cirGaussianCompensatedPriceLaw hb v
  have hc := cirConvolvedStationaryPriceDensity_normalized hb (gaussianReal ((v : ℝ)/2) v)
  exact ⟨hc.2.1.measurable,fun x => (hc.1 x).le,
    inferInstanceAs (IsProbabilityMeasure
      ((cirGaussianCompensatedPriceLaw b v).prod (gammaMeasure ν rate)))⟩

theorem cirPriceGammaLaw_zeroPerturbation (j : ℝ) (p : ℝ → ℝ) (hp : Measurable p)
    (u : Lp ℝ 2 (cirEnergyMeasure ν rate j false)) (hu : u = 0) :
    (cirPriceGammaLaw ν rate p).withDensity (fun z => ENNReal.ofReal (1 + u z)) =
      cirPriceGammaLaw ν rate p := by
  have hac : cirPriceGammaLaw ν rate p ≪ cirEnergyMeasure ν rate j false := by
    rw [cirPriceGammaLaw, cirLightEnergyMeasure_withDensity_price hν hr j p hp]
    exact withDensity_absolutelyContinuous _ _
  refine Eq.trans (withDensity_congr_ae ?_) withDensity_one
  subst u
  exact (hac.ae_eq (Lp.coeFn_zero ℝ 2 _)).mono fun z hz => by
    simp only [hz, Pi.zero_apply, add_zero, ENNReal.ofReal_one, Pi.one_apply]

end DufetelleMath.MathematicalFinance
