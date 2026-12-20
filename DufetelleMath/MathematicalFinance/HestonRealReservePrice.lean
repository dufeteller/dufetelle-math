import DufetelleMath.MathematicalFinance.ComplexGaussianProductRealLaw
import DufetelleMath.MathematicalFinance.HestonConditionalProductEnvelope

/-! Real Heston cell prices in independent normal reserve coordinates. -/

open Filter MeasureTheory ProbabilityTheory

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- Pushing the standard normal through the real affine volatility map
gives the Gaussian law with the corresponding variance. -/
theorem gaussianReal_standard_map_volatility (z a : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (gaussianReal 0 1).map (fun x => z+a*Real.sqrt q*x) =
      gaussianReal z (Real.toNNReal (a^2*q)) := by
  have hVar : NNReal.mk ((a*Real.sqrt q)^2) (sq_nonneg _) * 1 = Real.toNNReal (a^2*q) := by
    rw [mul_one]
    apply NNReal.eq
    change (a*Real.sqrt q)^2 = (Real.toNNReal (a^2*q) : ℝ)
    rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hq),mul_pow,Real.sq_sqrt hq]
  rw [show (fun x : ℝ => z+a*Real.sqrt q*x) = (z+·) ∘ (a*Real.sqrt q*·) from rfl,
    ← Measure.map_map (by fun_prop : Measurable (z+·)) (by fun_prop : Measurable (a*Real.sqrt q*·)),
    gaussianReal_map_const_mul,gaussianReal_map_const_add,hVar,mul_zero,zero_add]

/-- At positive multipliers the Heston conditional price is the expectation
over two independent standard normal reserves with the actual CIR cell data. -/
theorem hestonConditionalIncrementProductPayoff_ofReal_eq_standard_reserves
    (φ : ℝ × ℝ → ℂ) (hφ : Measurable φ) {ρ A₁ A₂ a b : ℝ} (hρ : 0 < 1-ρ^2)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (ha : 0 < a) (hb : 0 < b) (Z₁ Z₂ : ℝ) :
    hestonConditionalIncrementProductPayoff φ ρ A₁ A₂ Z₁ Z₂ (a : ℂ) (b : ℂ) =
      ∫ x : ℝ × ℝ, φ (a*ρ*Z₁-a^2*A₁/2+a*Real.sqrt ((1-ρ^2)*A₁)*x.1,
        b*ρ*Z₂-b^2*A₂/2+b*Real.sqrt ((1-ρ^2)*A₂)*x.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let q₁ := (1-ρ^2)*A₁
  let q₂ := (1-ρ^2)*A₂
  let m₁ := a*ρ*Z₁-a^2*A₁/2
  let m₂ := b*ρ*Z₂-b^2*A₂/2
  let γ := gaussianReal 0 1
  let T₁ (x : ℝ) := m₁+a*Real.sqrt q₁*x
  let T₂ (x : ℝ) := m₂+b*Real.sqrt q₂*x
  have hq₁ : 0 < q₁ := mul_pos hρ hA₁
  have hq₂ : 0 < q₂ := mul_pos hρ hA₂
  have hT₁ : Measurable T₁ := by dsimp only [T₁]; fun_prop
  have hT₂ : Measurable T₂ := by dsimp only [T₂]; fun_prop
  have hM₁ : complexVolatilityGaussianMean (a : ℂ) ρ Z₁ A₁ = (m₁ : ℂ) := by
    simp only [complexVolatilityGaussianMean,m₁,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_pow,Complex.ofReal_ofNat]
    ring
  have hM₂ : complexVolatilityGaussianMean (b : ℂ) ρ Z₂ A₂ = (m₂ : ℂ) := by
    simp only [complexVolatilityGaussianMean,m₂,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_pow,Complex.ofReal_ofNat]
    ring
  change complexGaussianProductPayoff φ (a : ℂ) (b : ℂ)
      (complexVolatilityGaussianMean a ρ Z₁ A₁) (complexVolatilityGaussianMean b ρ Z₂ A₂) q₁ q₂ =
    ∫ x, φ (Prod.map T₁ T₂ x) ∂γ.prod γ
  rw [hM₁,hM₂,complexGaussianProductPayoff_ofReal_eq_integral_gaussianReal φ ha hb hq₁ hq₂,
    ← gaussianReal_standard_map_volatility m₁ a hq₁.le,← gaussianReal_standard_map_volatility m₂ b hq₂.le,
    Measure.map_prod_map γ γ hT₁ hT₂,integral_map (hT₁.prodMap hT₂).aemeasurable hφ.aestronglyMeasurable]

end DufetelleMath.MathematicalFinance
