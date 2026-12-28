/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! A density ceiling for the reserved Gaussian noise gives a linear
band estimate without demanding that the perturbed return be
independent of the reserved noise. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- After fixing the outside data, any crossing event contained in the
reference band is controlled by its conditional density and width. Its
description may depend on the reserved noise. -/
theorem reservedNoise_crossing_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (density : Ω → ℝ → ℝ≥0∞) (D G : Ω → ℝ≥0∞)
    (H : Ω → ℝ≥0) (r : ℝ≥0) (k : ℝ) (crossing : Ω → Set ℝ)
    (hDensity : ∀ ω z, density ω z ≤ D ω)
    (hCross : ∀ ω, crossing ω ⊆ Icc (k-r*H ω) (k+r*H ω)) :
    (∫⁻ ω, (∫⁻ z in crossing ω, G ω*density ω z) ∂μ) ≤
      ∫⁻ ω, 2*(r:ℝ≥0∞)*(D ω*G ω*(H ω:ℝ≥0∞)) ∂μ := by
  apply lintegral_mono
  intro ω
  let a : ℝ := (r:ℝ)*(H ω:ℝ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  calc
    _ ≤ ∫⁻ z in Icc (k-a) (k+a), G ω*density ω z := lintegral_mono_set (hCross ω)
    _ ≤ ∫⁻ _ in Icc (k-a) (k+a), G ω*D ω := by
      exact lintegral_mono (fun z => mul_le_mul_of_nonneg_left (hDensity ω z) zero_le)
    _ = G ω*D ω * ENNReal.ofReal (2*a) := by
      rw [setLIntegral_const,Real.volume_Icc,show k+a-(k-a) = 2*a by ring]
    _ = _ := by
      dsimp only [a]
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_mul r.coe_nonneg,ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_coe_nnreal]
      norm_num only [ENNReal.ofReal_ofNat]
      ac_rfl

/-- For a Gaussian conditional density, the uniform ceiling is the
reciprocal of the square root of twice pi times the reserved variance. -/
theorem reservedGaussianNoise_crossing_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (mean : Ω → ℝ) (variance H : Ω → ℝ≥0) (G : Ω → ℝ≥0∞)
    (r : ℝ≥0) (k : ℝ) (crossing : Ω → Set ℝ)
    (hCross : ∀ ω, crossing ω ⊆ Icc (k-r*H ω) (k+r*H ω)) :
    (∫⁻ ω, (∫⁻ z in crossing ω, G ω*gaussianPDF (mean ω) (variance ω) z) ∂μ) ≤
      ∫⁻ ω, 2*(r:ℝ≥0∞)*
        (ENNReal.ofReal ((Real.sqrt (2*Real.pi*(variance ω:ℝ)))⁻¹)*G ω*(H ω:ℝ≥0∞)) ∂μ := by
  refine reservedNoise_crossing_lintegral_le μ (fun ω => gaussianPDF (mean ω) (variance ω))
    (fun ω => ENNReal.ofReal ((Real.sqrt (2*Real.pi*(variance ω:ℝ)))⁻¹)) G H r k crossing
    (fun ω z => ?_) hCross
  unfold gaussianPDF gaussianPDFReal
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

end DufetelleMath.Probability
