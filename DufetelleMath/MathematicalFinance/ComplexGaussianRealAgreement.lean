import DufetelleMath.MathematicalFinance.ComplexVolatilityGaussian
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Agreement of the complex Gaussian continuation with the positive real density. -/

open MeasureTheory ProbabilityTheory

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- At each positive real multiplier, the complex kernel is the ordinary
Gaussian density at variance `a²q`, regarded as a complex number. -/
theorem complexVolatilityGaussianKernel_ofReal_eq {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (z x : ℝ) :
    complexVolatilityGaussianKernel (a : ℂ) (z : ℂ) q x =
      (gaussianPDFReal z (Real.toNNReal (a^2*q)) x : ℂ) := by
  have hv : 0 ≤ a^2*q := by positivity
  have hNorm : Real.sqrt (2*Real.pi*(a^2*q)) = a*Real.sqrt (2*Real.pi*q) := by
    rw [show 2*Real.pi*(a^2*q) = a^2*(2*Real.pi*q) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
  have hExp : -(x-z)^2/(2*q)/a^2 = -(x-z)^2/(2*(a^2*q)) := by
    field_simp [ha.ne',hq.ne']
  have hCast : complexVolatilityGaussianKernel (a : ℂ) (z : ℂ) q x =
      (Real.exp (-(x-z)^2/(2*q)/a^2)/(a*Real.sqrt (2*Real.pi*q)) : ℝ) := by
    unfold complexVolatilityGaussianKernel
    simp only [Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow,
      Complex.ofReal_sub,Complex.ofReal_mul]
  rw [hCast,gaussianPDFReal,Real.coe_toNNReal _ hv,hNorm,hExp]
  congr 1
  rw [div_eq_inv_mul]

end DufetelleMath.MathematicalFinance
