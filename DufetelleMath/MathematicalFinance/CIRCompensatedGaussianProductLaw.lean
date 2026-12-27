/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianGarding
import DufetelleMath.MathematicalFinance.CIRStationaryInitialTraceLaw

/-! Product probability laws at the compensated Gaussian reference. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical law of log-price at a given accumulated variance. -/
noncomputable def cirGaussianCompensatedPriceLaw (b : ℝ) (v : ℝ≥0) : Measure ℝ :=
  volume.withDensity (ENNReal.ofReal ∘ cirGaussianCompensatedPriceDensity b v)

/-- The time-marginal joint law pairs the compensated log-price with the stationary gamma factor. -/
noncomputable def cirGaussianCompensatedJointLaw (b ν rate : ℝ) (v : ℝ≥0) : Measure (ℝ × ℝ) :=
  (cirGaussianCompensatedPriceLaw b v).prod (gammaMeasure ν rate)

/-- The Gaussian price measure has unit mass also at the initial variance. -/
theorem isProbabilityMeasure_cirGaussianCompensatedPriceLaw {b : ℝ} (hb : 1 ≤ b) (v : ℝ≥0) :
    IsProbabilityMeasure (cirGaussianCompensatedPriceLaw b v) := by
  obtain ⟨hp,_,hi,hm⟩ := cirConvolvedStationaryPriceDensity_normalized hb (gaussianReal ((v : ℝ)/2) v)
  constructor
  rw [cirGaussianCompensatedPriceLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change ∫⁻ x, ENNReal.ofReal (cirConvolvedStationaryPriceDensity b (gaussianReal ((v : ℝ)/2) v) x) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => (hp x).le)),hm,ENNReal.ofReal_one]

/-- The compensated joint law starts at the actual product entrance. -/
theorem cirGaussianCompensatedJointLaw_zero (b ν rate : ℝ) :
    cirGaussianCompensatedJointLaw b ν rate 0 = cirStationaryInitialTraceLaw b ν rate := by
  rw [cirGaussianCompensatedJointLaw,cirGaussianCompensatedPriceLaw,cirGaussianCompensatedPriceDensity_zero]
  rfl

/-- The compensated marginal price law has integrable spot and the original spot expectation. -/
theorem cirGaussianCompensatedPriceLaw_integrableSpot {b : ℝ} (hb : 1 < b) (v : ℝ≥0) :
    Integrable Real.exp (cirGaussianCompensatedPriceLaw b v) ∧
      (∫ x, Real.exp x ∂cirGaussianCompensatedPriceLaw b v) = ∫ x, Real.exp x*cirStationaryPriceDensity b x := by
  let Q := cirGaussianCompensatedPriceDensity b v
  have hC : Continuous Q := (cirConvolvedStationaryPriceDensity_normalized hb.le (gaussianReal ((v : ℝ)/2) v)).2.1
  obtain ⟨hp,_,hi,he⟩ := cirGaussianCompensatedPriceDensity_law hb v
  have hx (x : ℝ) : (ENNReal.ofReal (Q x)).toReal = Q x := ENNReal.toReal_ofReal (hp x).le
  constructor
  · unfold cirGaussianCompensatedPriceLaw
    apply (integrable_withDensity_iff hC.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (g := Real.exp)).2
    simpa only [Function.comp_apply,hx,smul_eq_mul,mul_comm] using hi
  · have hm : Measurable (ENNReal.ofReal ∘ Q) := hC.measurable.ennreal_ofReal
    unfold cirGaussianCompensatedPriceLaw
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simpa only [Function.comp_apply,hx,smul_eq_mul,mul_comm] using he

/-- The stationary gamma product is a probability law and preserves the price expectation. -/
theorem cirGaussianCompensatedJointLaw_probability_and_spot {b ν rate : ℝ}
    (hb : 1 < b) (hν : 0 < ν) (hr : 0 < rate) (v : ℝ≥0) :
    IsProbabilityMeasure (cirGaussianCompensatedJointLaw b ν rate v) ∧
      Integrable (fun z : ℝ × ℝ => Real.exp z.1) (cirGaussianCompensatedJointLaw b ν rate v) ∧
      (∫ z, Real.exp z.1 ∂cirGaussianCompensatedJointLaw b ν rate v) = ∫ x, Real.exp x*cirStationaryPriceDensity b x := by
  let Q := cirGaussianCompensatedPriceLaw b v
  let γ := gammaMeasure ν rate
  let : IsProbabilityMeasure Q := isProbabilityMeasure_cirGaussianCompensatedPriceLaw hb.le v
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  obtain ⟨hi,he⟩ := cirGaussianCompensatedPriceLaw_integrableSpot hb v
  refine ⟨inferInstanceAs (IsProbabilityMeasure (Q.prod γ)),hi.comp_fst (ν := γ),?_⟩
  change (∫ z : ℝ × ℝ, Real.exp z.1 ∂Q.prod γ) = _
  have hγ : γ.real univ = 1 := by rw [Measure.real,measure_univ,ENNReal.toReal_one]
  rw [integral_fun_fst,hγ,one_smul]
  exact he

end DufetelleMath.MathematicalFinance
