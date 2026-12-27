/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryPriceConvolutionNormalization
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Preservation of the exponential moment by the compensated Gaussian price evolution. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace DufetelleMath.MathematicalFinance

/-- The exponential moment of the log-price convolution factors into the two exponential moments. -/
theorem cirConvolvedStationaryPriceDensity_spotMoment {b : ℝ} (hb : 1 < b)
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP : Integrable (fun y : ℝ => Real.exp (-y)) P) :
    Integrable (fun x => Real.exp x*cirConvolvedStationaryPriceDensity b P x) ∧
      (∫ x, Real.exp x*cirConvolvedStationaryPriceDensity b P x) =
        (∫ x, Real.exp x*cirStationaryPriceDensity b x)*(∫ y, Real.exp (-y) ∂P) := by
  let q := cirStationaryPriceDensity b
  let Q := cirConvolvedStationaryPriceDensity b P
  let g (x : ℝ) := Real.exp x*q x
  let w (y : ℝ) := Real.exp (-y)
  let G (x : ℝ) := Real.exp x*Q x
  have hqC := (contDiff_cirStationaryPriceDensity b).continuous
  have hq (x : ℝ) : 0 ≤ q x := ((cirStationaryPriceDensity_positive_and_mass hb.le).1 x).le
  have hg (x : ℝ) : 0 ≤ g x := mul_nonneg (Real.exp_nonneg _) (hq x)
  have hw (y : ℝ) : 0 ≤ w y := Real.exp_nonneg _
  have hN := cirConvolvedStationaryPriceDensity_normalized hb.le P
  have hG (x : ℝ) : 0 ≤ G x := mul_nonneg (Real.exp_nonneg _) (hN.1 x).le
  have hGI : Continuous G := Real.continuous_exp.mul hN.2.1
  have hgI : Integrable g := integrable_exp_mul_cirStationaryPriceDensity hb
  have hFact (x y : ℝ) : Real.exp x*q (x+y) = w y*g (x+y) := by
    change Real.exp x*q (x+y) = Real.exp (-y)*(Real.exp (x+y)*q (x+y))
    rw [← mul_assoc,← Real.exp_add,show -y+(x+y) = x by ring]
  have hOf (x : ℝ) : ENNReal.ofReal (G x) =
      ∫⁻ y, ENNReal.ofReal (Real.exp x*q (x+y)) ∂P := by
    have hInt := (integrable_cirStationaryPriceDensity_translate hb.le P x).const_mul (Real.exp x)
    have he := ofReal_integral_eq_lintegral_ofReal hInt
      (ae_of_all _ (fun y => mul_nonneg (Real.exp_nonneg x) (hq (x+y))))
    rw [integral_const_mul] at he
    exact he
  have hTot : (∫⁻ x, ENNReal.ofReal (G x)) =
      ENNReal.ofReal (∫ x, g x)*ENNReal.ofReal (∫ y, w y ∂P) := by
    simp_rw [hOf]
    have hMeas : AEMeasurable (Function.uncurry (fun x y : ℝ => ENNReal.ofReal (Real.exp x*q (x+y)))) (volume.prod P) :=
      ((Real.continuous_exp.measurable.comp measurable_fst).mul
        (hqC.measurable.comp (measurable_fst.add measurable_snd))).ennreal_ofReal.aemeasurable
    rw [lintegral_lintegral_swap hMeas]
    have hInner (y : ℝ) : (∫⁻ x, ENNReal.ofReal (Real.exp x*q (x+y))) =
        ENNReal.ofReal (w y)*ENNReal.ofReal (∫ x, g x) := by
      simp_rw [hFact,ENNReal.ofReal_mul (hw y)]
      have hm : Measurable (fun x => ENNReal.ofReal (g (x+y))) :=
        ((Real.continuous_exp.mul hqC).comp (continuous_id.add continuous_const)).measurable.ennreal_ofReal
      rw [lintegral_const_mul _ hm]
      rw [lintegral_add_right_eq_self (μ := volume) (fun x => ENNReal.ofReal (g x)),
        ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ hg)]
    simp_rw [hInner]
    have hwM : Measurable (fun y => ENNReal.ofReal (w y)) :=
      (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
    rw [lintegral_mul_const _ hwM,
      ← ofReal_integral_eq_lintegral_ofReal hP (ae_of_all _ hw), mul_comm]
  have hInt : Integrable G := ⟨hGI.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hG)).mpr
      (hTot ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩
  have he := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hG)
  rw [hTot,← ENNReal.ofReal_mul (integral_nonneg hg)] at he
  exact ⟨hInt,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hG)
    (mul_nonneg (integral_nonneg hg) (integral_nonneg hw))).mp he⟩

/-- The price averaging shift has positive mean equal to half its variance. -/
noncomputable def cirGaussianCompensatedPriceDensity (b : ℝ) (v : ℝ≥0) : ℝ → ℝ :=
  cirConvolvedStationaryPriceDensity b (gaussianReal (v/2) v)

/-- The Gaussian compensated reference starts at the original price density. -/
theorem cirGaussianCompensatedPriceDensity_zero (b : ℝ) :
    cirGaussianCompensatedPriceDensity b 0 = cirStationaryPriceDensity b := by
  funext x
  simp [cirGaussianCompensatedPriceDensity,cirConvolvedStationaryPriceDensity,gaussianReal_zero_var]

/-- The Gaussian reference has unit mass and preserves the original spot expectation at every variance. -/
theorem cirGaussianCompensatedPriceDensity_law {b : ℝ} (hb : 1 < b) (v : ℝ≥0) :
    (∀ x, 0 < cirGaussianCompensatedPriceDensity b v x) ∧
      (∫ x, cirGaussianCompensatedPriceDensity b v x) = 1 ∧
      Integrable (fun x => Real.exp x*cirGaussianCompensatedPriceDensity b v x) ∧
      (∫ x, Real.exp x*cirGaussianCompensatedPriceDensity b v x) =
        ∫ x, Real.exp x*cirStationaryPriceDensity b x := by
  let P := gaussianReal (v/2) v
  have hP : Integrable (fun y => Real.exp (-y)) P := by
    simpa only [neg_one_mul] using integrable_exp_mul_gaussianReal (μ := (v : ℝ)/2) (v := v) (-1)
  have hW : (∫ y, Real.exp (-y) ∂P) = 1 := by
    have hm := congrFun (mgf_fun_id_gaussianReal (μ := (v : ℝ)/2) (v := v)) (-1)
    change (∫ y, Real.exp (-1*y) ∂P) = Real.exp ((v : ℝ)/2*(-1)+(v : ℝ)*(-1)^2/2) at hm
    simpa [show (v : ℝ)/2*(-1)+(v : ℝ)*(-1)^2/2 = 0 by ring] using hm
  obtain ⟨hPos,_,_,hMass⟩ := cirConvolvedStationaryPriceDensity_normalized hb.le P
  obtain ⟨hInt,hEq⟩ := cirConvolvedStationaryPriceDensity_spotMoment hb P hP
  exact ⟨hPos,hMass,hInt, hEq.trans (by rw [hW,mul_one])⟩

end DufetelleMath.MathematicalFinance
