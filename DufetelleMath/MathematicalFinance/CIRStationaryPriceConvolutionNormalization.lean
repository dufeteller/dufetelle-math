/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryPriceConvolutionRelativeJets
import DufetelleMath.MathematicalFinance.CIRStationaryInitialTraceLaw

/-! Probability mass of a convolved stationary reference. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

private theorem abs_cirStationaryPriceDensity_le_inverseMass {b : ℝ} (hb : 1 ≤ b) (x : ℝ) :
    ‖cirStationaryPriceDensity b x‖ ≤ (∫ y, cirStationaryRawPriceDensity b y)⁻¹ := by
  let B := (∫ y, cirStationaryRawPriceDensity b y)⁻¹
  have hB : 0 ≤ B := inv_nonneg.mpr (integral_nonneg (fun _ => Real.exp_nonneg _))
  have hq := (cirStationaryPriceDensity_positive_and_mass hb).1 x
  rw [Real.norm_of_nonneg hq.le]
  change B*Real.exp (-b*Real.sqrt (1+x^2)) ≤ B
  have hn : -b*Real.sqrt (1+x^2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_one.trans hb)) (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hn) hB).trans_eq (mul_one B)

/-- Each translation of the bounded initial profile is integrable against the averaging probability. -/
theorem integrable_cirStationaryPriceDensity_translate {b : ℝ} (hb : 1 ≤ b)
    (P : Measure ℝ) [IsProbabilityMeasure P] (x : ℝ) :
    Integrable (fun y => cirStationaryPriceDensity b (x+y)) P :=
  (integrable_const ((∫ y, cirStationaryRawPriceDensity b y)⁻¹)).mono'
    (((contDiff_cirStationaryPriceDensity b).continuous.comp
      (continuous_const.add continuous_id)).aestronglyMeasurable)
    (ae_of_all _ (fun y => abs_cirStationaryPriceDensity_le_inverseMass hb (x+y)))

/-- The probability convolution keeps the normalized mass and stays
strictly positive at every log-price. -/
theorem cirConvolvedStationaryPriceDensity_normalized {b : ℝ} (hb : 1 ≤ b)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    (∀ x, 0 < cirConvolvedStationaryPriceDensity b P x) ∧
      Continuous (cirConvolvedStationaryPriceDensity b P) ∧
      Integrable (cirConvolvedStationaryPriceDensity b P) ∧
      (∫ x, cirConvolvedStationaryPriceDensity b P x) = 1 := by
  let q := cirStationaryPriceDensity b
  let Q := cirConvolvedStationaryPriceDensity b P
  let B := (∫ y, cirStationaryRawPriceDensity b y)⁻¹
  have hq (x : ℝ) : 0 < q x := (cirStationaryPriceDensity_positive_and_mass hb).1 x
  have hqC : Continuous q := (contDiff_cirStationaryPriceDensity b).continuous
  have hAbs (x : ℝ) : ‖q x‖ ≤ B := abs_cirStationaryPriceDensity_le_inverseMass hb x
  have hm (x : ℝ) : AEStronglyMeasurable (fun y => q (x+y)) P :=
    (hqC.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hInt (x : ℝ) : Integrable (fun y => q (x+y)) P :=
    integrable_cirStationaryPriceDensity_translate hb P x
  obtain ⟨_,_,hqPos⟩ := cirConvolvedStationaryPriceDensity_relativeDerivBound hb 0
  have hPos : ∀ x, 0 < Q x := (hqPos P).1
  have hCont : Continuous Q := continuous_iff_continuousAt.mpr fun x => by
    change Tendsto (fun s => ∫ y, q (s+y) ∂P) (𝓝 x) (𝓝 (∫ y, q (x+y) ∂P))
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · exact Eventually.of_forall hm
    · exact Eventually.of_forall (fun s => ae_of_all _ (fun y => hAbs (s+y)))
    · exact integrable_const _
    · exact ae_of_all _ (fun y => (hqC.comp (continuous_id.add continuous_const)).continuousAt.tendsto)
  have hOf (x : ℝ) : ENNReal.ofReal (Q x) = ∫⁻ y, ENNReal.ofReal (q (x+y)) ∂P :=
    ofReal_integral_eq_lintegral_ofReal (hInt x) (ae_of_all _ (fun y => (hq (x+y)).le))
  have hqI := (cirStationaryPriceDensity_positive_and_mass hb).2
  have hRaw : (∫⁻ y, ENNReal.ofReal (q y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hqI.1 (ae_of_all _ (fun y => (hq y).le)),hqI.2,ENNReal.ofReal_one]
  have hMass : (∫⁻ x, ENNReal.ofReal (Q x)) = 1 := by
    simp_rw [hOf]
    have hMeas : AEMeasurable (Function.uncurry (fun x y : ℝ => ENNReal.ofReal (q (x+y)))) (volume.prod P) :=
      (hqC.measurable.comp (measurable_fst.add measurable_snd)).ennreal_ofReal.aemeasurable
    rw [lintegral_lintegral_swap hMeas]
    simp_rw [lintegral_add_right_eq_self (μ := volume) (fun x => ENNReal.ofReal (q x)),hRaw,lintegral_const,measure_univ,mul_one]
  have hQI : Integrable Q := ⟨hCont.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => (hPos x).le))).mpr (hMass ▸ ENNReal.one_lt_top)⟩
  have hEq := ofReal_integral_eq_lintegral_ofReal hQI (ae_of_all _ (fun x => (hPos x).le))
  rw [hMass] at hEq
  have hMassReal := congrArg ENNReal.toReal hEq
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun x => (hPos x).le)),ENNReal.toReal_one] at hMassReal
  exact ⟨hPos,hCont,hQI,hMassReal⟩

end DufetelleMath.MathematicalFinance
