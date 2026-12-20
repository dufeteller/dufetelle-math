import DufetelleMath.MathematicalFinance.ComplexGaussianProductPayoff
import DufetelleMath.MathematicalFinance.ComplexGaussianRealAgreement
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Identifying the real restriction of the complex price with a Gaussian product law. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- For positive real multipliers the two-increment conditional price is
exactly the expectation under the product of the two real Gaussian laws. -/
theorem complexGaussianProductPayoff_ofReal_eq_integral_gaussianReal
    (φ : ℝ × ℝ → ℂ) {a b q₁ q₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (z₁ z₂ : ℝ) :
    complexGaussianProductPayoff φ (a : ℂ) (b : ℂ) (z₁ : ℂ) (z₂ : ℂ) q₁ q₂ =
      ∫ x, φ x ∂(gaussianReal z₁ (Real.toNNReal (a^2*q₁))).prod (gaussianReal z₂ (Real.toNNReal (b^2*q₂))) := by
  let v₁ := Real.toNNReal (a^2*q₁)
  let v₂ := Real.toNNReal (b^2*q₂)
  let D₁ (x : ℝ) := gaussianPDFReal z₁ v₁ x
  let D₂ (x : ℝ) := gaussianPDFReal z₂ v₂ x
  let D (x : ℝ × ℝ) := Real.toNNReal (D₁ x.1*D₂ x.2)
  have hv₁ : 0 < v₁ := Real.toNNReal_pos.mpr (by positivity)
  have hv₂ : 0 < v₂ := Real.toNNReal_pos.mpr (by positivity)
  have hn (x : ℝ × ℝ) : 0 ≤ D₁ x.1*D₂ x.2 := mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  have hD₁ : Measurable D₁ := measurable_gaussianPDFReal _ _
  have hD₂ : Measurable D₂ := measurable_gaussianPDFReal _ _
  have hD : Measurable D := ((hD₁.comp measurable_fst).mul (hD₂.comp measurable_snd)).real_toNNReal
  have hMeasure : (gaussianReal z₁ v₁).prod (gaussianReal z₂ v₂) =
      (volume.prod volume).withDensity (fun x => (D x : ℝ≥0∞)) := by
    rw [gaussianReal_of_var_ne_zero z₁ hv₁.ne',gaussianReal_of_var_ne_zero z₂ hv₂.ne',
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
    congr 1
    funext x
    change ENNReal.ofReal (D₁ x.1)*ENNReal.ofReal (D₂ x.2) = ↑(Real.toNNReal (D₁ x.1*D₂ x.2))
    exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)).symm
  change complexGaussianProductPayoff φ _ _ _ _ _ _ = ∫ x, φ x ∂(gaussianReal z₁ v₁).prod (gaussianReal z₂ v₂)
  rw [hMeasure,integral_withDensity_eq_integral_smul hD]
  unfold complexGaussianProductPayoff
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [complexVolatilityGaussianKernel_ofReal_eq ha hq₁ z₁ x.1,
    complexVolatilityGaussianKernel_ofReal_eq hb hq₂ z₂ x.2]
  change φ x*((D₁ x.1 : ℂ)*(D₂ x.2 : ℂ)) = ((D x : ℝ) : ℂ)*φ x
  rw [show (D x : ℝ) = D₁ x.1*D₂ x.2 from Real.coe_toNNReal _ (hn x),Complex.ofReal_mul,mul_comm]

end DufetelleMath.MathematicalFinance
