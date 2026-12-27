/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianWeakLawTime
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianProductLaw

/-! Identification of the compensated weak densities with expectations under the physical product law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical product expectation agrees with the density integral on the positive strip. -/
theorem cirCompensatedGaussianJointLaw_integral_interior {b ν rate : ℝ} (hb : 1 ≤ b)
    (hν : 0 < ν) (hr : 0 < rate) (v : ℝ≥0) (φ : ℝ × ℝ → ℝ)
    (hφI : tsupport φ ⊆ Prod.snd ⁻¹' Ioi 0) :
    (∫ z, φ z ∂cirGaussianCompensatedJointLaw b ν rate v) =
      cirCompensatedGammaStripIntegral ν rate (fun z => cirGaussianCompensatedPriceDensity b v z.1*φ z) := by
  let Q := cirGaussianCompensatedPriceDensity b v
  let π := gammaPDFReal ν rate
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let σ : Set (ℝ × ℝ) := univ ×ˢ Ioi 0
  let W (z : ℝ × ℝ) := ENNReal.ofReal (Q z.1)*ENNReal.ofReal (π z.2)
  have hQ := cirConvolvedStationaryPriceDensity_normalized hb (gaussianReal ((v : ℝ)/2) v)
  have hQM : Measurable (ENNReal.ofReal ∘ Q) := hQ.2.1.measurable.ennreal_ofReal
  have hπM : Measurable (ENNReal.ofReal ∘ π) := (measurable_gammaPDFReal ν rate).ennreal_ofReal
  have hWM : Measurable W := (hQM.comp measurable_fst).mul (hπM.comp measurable_snd)
  have hWfinite : ∀ᵐ z ∂μ, W z < (⊤ : ℝ≥0∞) := ae_of_all _ fun z =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hμ : cirGaussianCompensatedJointLaw b ν rate v = μ.withDensity W := by
    change (volume.withDensity (ENNReal.ofReal ∘ Q)).prod (volume.withDensity (ENNReal.ofReal ∘ π)) = _
    exact prod_withDensity hQM hπM
  have hW (z : ℝ × ℝ) : (W z).toReal • φ z = Q z.1*φ z*π z.2 := by
    change (ENNReal.ofReal (Q z.1)*ENNReal.ofReal (π z.2)).toReal*φ z = _
    have hQpos : 0 ≤ Q z.1 := (hQ.1 z.1).le
    have hπpos : 0 ≤ π z.2 := gammaPDFReal_nonneg hν hr z.2
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hQpos,ENNReal.toReal_ofReal hπpos]
    ring
  have hφ (z : ℝ × ℝ) (hz : z ∉ σ) : Q z.1*φ z*π z.2 = 0 := by
    have hz' : z ∉ tsupport φ := fun h => hz ⟨mem_univ _,hφI h⟩
    rw [image_eq_zero_of_notMem_tsupport hz',mul_zero,zero_mul]
  have hR : μ.restrict σ = (volume : Measure ℝ).prod (volume.restrict (Ioi 0)) := by
    rw [show σ = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) from rfl,← Measure.prod_restrict,Measure.restrict_univ]
  rw [hμ,integral_withDensity_eq_integral_toReal_smul hWM hWfinite]
  simp_rw [hW]
  change (∫ z, Q z.1*φ z*π z.2 ∂μ) = ∫ z, Q z.1*φ z*π z.2 ∂(volume.prod (volume.restrict (Ioi 0)))
  rw [← hR]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hφ).symm

/-- Compact interior test expectations under the physical compensated law have the density time derivative. -/
theorem hasDerivAt_cirCompensatedGaussianJointLaw_expectation {a b ν rate t : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (hν : 0 < ν) (hr : 0 < rate) (ht : 0 < t)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφC : HasCompactSupport φ)
    (hφI : tsupport φ ⊆ Prod.snd ⁻¹' Ioi 0) :
    HasDerivAt (fun s => ∫ z, φ z ∂cirGaussianCompensatedJointLaw b ν rate (a*s).toNNReal)
      (cirCompensatedGammaStripIntegral ν rate (fun z =>
        deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s z.1) t*φ z)) t :=
  (hasDerivAt_cirCompensatedGaussianProduct_testIntegral ha hb ht hφ hφC hφI).congr_of_eventuallyEq
    (Eventually.of_forall (fun s => cirCompensatedGaussianJointLaw_integral_interior hb hν hr (a*s).toNNReal φ hφI))

end DufetelleMath.MathematicalFinance
