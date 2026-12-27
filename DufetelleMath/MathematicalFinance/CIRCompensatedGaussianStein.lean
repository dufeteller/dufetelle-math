/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Gaussian integration by parts for the compensated price evolution. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

private theorem hasDerivAt_stdGaussianPDF (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x*gaussianPDFReal 0 1 x)) x := by
  have hSq : HasDerivAt (fun y : ℝ => -(y^2)/2) (-(2*x)/2) x := by
    have h := (((hasDerivAt_id x).pow 2).neg).div_const 2
    convert h using 1
    · rfl
    · norm_num
  have h := hSq.exp.const_mul (Real.sqrt (2*Real.pi))⁻¹
  convert h using 1
  · funext y
    simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
  · simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
    ring

private theorem integrable_stdGaussianPDF_mul {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) : Integrable (fun z => gaussianPDFReal 0 1 z*f z) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : ℝ≥0) ≠ 0)] at hf
  have h := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (ae_of_all _ (fun _ => gaussianPDF_lt_top))).mp hf
  simpa only [smul_eq_mul,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using h

private theorem integrable_gaussianReal_std_id : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
  exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1)

/-- The standard Gaussian pairs multiplication by its argument with the first derivative. -/
theorem cirStdGaussian_integral_mul_eq_integral_derivative {f df : ℝ → ℝ}
    (hDiff : ∀ z, HasDerivAt f (df z) z) (hdf : Continuous df)
    {B D : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) (hD : ∀ z, ‖df z‖ ≤ D) :
    (∫ z, z*f z ∂gaussianReal 0 1) = ∫ z, df z ∂gaussianReal 0 1 := by
  let d := gaussianPDFReal 0 1
  let P := gaussianReal 0 1
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun z => (hDiff z).continuousAt
  have hdfI : Integrable df P := (integrable_const D).mono' hdf.aestronglyMeasurable (ae_of_all _ hD)
  have hzI : Integrable (fun z => z*f z) P := by
    refine (integrable_gaussianReal_std_id.norm.const_mul B).mono'
      ((continuous_id.mul hf).aestronglyMeasurable) (ae_of_all _ (fun z => ?_))
    rw [norm_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)
  have hdDf : Integrable (fun z => d z*df z) := integrable_stdGaussianPDF_mul hdfI
  have hdd (z : ℝ) : f z * -(z*d z) = -(d z*(z*f z)) := by ring
  have hfd : Integrable (fun z => f z * -(z*d z)) := by
    simp_rw [hdd]
    exact (integrable_stdGaussianPDF_mul hzI).neg
  have hProd : Integrable (fun z => f z * d z) := by
    simp_rw [mul_comm (f _) (d _)]
    exact integrable_stdGaussianPDF_mul ((integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB))
  have hfd' : Integrable (f * fun z => -(z*d z)) := hfd
  have hdDf' : Integrable (df*d) := by
    change Integrable (fun z => df z*d z)
    simpa only [mul_comm (d _) (df _)] using hdDf
  have hParts : (∫ z, f z * -(z*d z)) = -(∫ z, df z*d z) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun z _ => hDiff z) (fun z _ => hasDerivAt_stdGaussianPDF z) hfd' hdDf' hProd
  simp_rw [hdd,integral_neg] at hParts
  have hEq : (∫ z, d z*(z*f z)) = ∫ z, d z*df z := by
    have he := neg_injective hParts
    simpa only [mul_comm (d _) (df _)] using he
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  exact hEq

end DufetelleMath.MathematicalFinance
