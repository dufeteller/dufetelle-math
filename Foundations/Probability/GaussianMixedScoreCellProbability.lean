import Foundations.Probability.GaussianMixedScoreCellBound
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The probability factor in the dyadic Gaussian-score estimate. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Probability

/-- At rate one eighth, the contribution of a single variance band
has the factor `3^(1/4)` times its square-root probability. -/
theorem lintegral_scoreCell_half_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {A Z : Ω → ℝ} (hA : Measurable A) (hZ : Measurable Z)
    (hNonneg : ∀ᵐ ω ∂μ, 0 ≤ A ω) {d : ℝ} (hd : 0 < d)
    (hExp : ∀ x : ℝ, (∫⁻ ω, ENNReal.ofReal (Real.exp (x*Z ω-x^2*A ω/2)) ∂μ) ≤ 1) :
    let band := {ω | d ≤ A ω ∧ A ω ≤ 2*d}
    (∫⁻ ω in band, ENNReal.ofReal (Real.exp ((Z ω)^2/(8*A ω))) ∂μ) ≤
      ENNReal.ofReal ((3 : ℝ)^(1/4 : ℝ))*(μ band)^(1/2 : ℝ) := by
  intro band
  let f (ω : Ω) := ENNReal.ofReal (Real.exp ((Z ω)^2/(8*A ω)))
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hc : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict band) hc hf.aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  have hSq (ω : Ω) : f ω ^ (2 : ℝ) = ENNReal.ofReal (Real.exp ((Z ω)^2/(4*A ω))) := by
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_nonneg (p := 2) (Real.exp_nonneg _) (by norm_num),
      Real.rpow_two,← Real.exp_nat_mul]
    congr 2
    ring
  have hMass : (∫⁻ _ in band, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) = μ band := by
    simp
  have hTerm := lintegral_scoreCell_le_sqrt_three hA hZ hNonneg hd hExp
  have hConst : (ENNReal.ofReal (Real.sqrt 3)) ^ (1/2 : ℝ) = ENNReal.ofReal ((3 : ℝ)^(1/4 : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (p := 1/2) (Real.sqrt_nonneg _) (by norm_num),
      Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 2 <;> norm_num
  have hH : (∫⁻ ω in band, f ω ∂μ) ≤
      (∫⁻ ω in band, ENNReal.ofReal (Real.exp ((Z ω)^2/(4*A ω))) ∂μ)^(1/2 : ℝ)*
        (μ band)^(1/2 : ℝ) := by
    simpa only [Pi.mul_apply,mul_one,hSq,hMass] using hHolder
  change (∫⁻ ω in band, f ω ∂μ) ≤ _
  refine hH.trans ?_
  rw [← hConst]
  gcongr

end DufetelleMath.Probability
