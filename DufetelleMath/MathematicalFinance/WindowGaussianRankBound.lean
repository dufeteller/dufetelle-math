import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! A positive-probability occupancy event yields an explicit Gaussian
minorant for the leading diagonal of a short-window smile. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The Gaussian density is bounded below at the strike when the
integrated variance lies in a compact positive interval and the mean
is bounded. -/
theorem windowGaussian_density_lower_bound {Amin Amax U z m : ℝ} {A : ℝ≥0}
    (hMin : 0 < Amin) (hLow : Amin ≤ (A:ℝ)) (hHigh : (A:ℝ) ≤ Amax)
    (hMean : |m| ≤ U) :
    Real.exp (-(|z|+U)^2/(2*Amin))/Real.sqrt (2*Real.pi*Amax) ≤
      gaussianPDFReal m A z := by
  have hA : 0 < (A:ℝ) := hMin.trans_le hLow
  have hPosMax : 0 < Amax := hA.trans_le hHigh
  have hDiff : |z-m| ≤ |z|+U := (abs_sub _ _).trans (add_le_add_right hMean _)
  have hSq : (z-m)^2 ≤ (|z|+U)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hDiff 2
  have hDecay : (z-m)^2/(2*(A:ℝ)) ≤ (|z|+U)^2/(2*Amin) :=
    div_le_div₀ (sq_nonneg _) hSq (by positivity)
      (mul_le_mul_of_nonneg_left hLow (by norm_num))
  have hExp := Real.exp_le_exp.mpr (neg_le_neg hDecay)
  have hCoeff : Real.sqrt (2*Real.pi*(A:ℝ)) ≤ Real.sqrt (2*Real.pi*Amax) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hHigh (by positivity))
  unfold gaussianPDFReal
  rw [inv_mul_eq_div,neg_div,neg_div]
  exact div_le_div₀ (Real.exp_nonneg _) hExp (by positivity) hCoeff

/-- Occupation on the selected event contributes the product of its
probability, its occupied variance floor and the uniform density floor. -/
theorem integral_occupation_windowGaussian_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (event : Set Ω) (hEvent : MeasurableSet event)
    (I m : Ω → ℝ) (A : Ω → ℝ≥0) {i₀ p₀ Amin Amax U z : ℝ}
    (hi₀ : 0 ≤ i₀) (hMin : 0 < Amin) (hMass : p₀ ≤ μ.real event)
    (hI : ∀ᵐ ω ∂μ, 0 ≤ I ω)
    (hB : ∀ ω ∈ event, i₀ ≤ I ω ∧ Amin ≤ (A ω:ℝ) ∧ (A ω:ℝ) ≤ Amax ∧ |m ω| ≤ U)
    (hInt : Integrable (fun ω => I ω*gaussianPDFReal (m ω) (A ω) z) μ) :
    p₀*i₀*(Real.exp (-(|z|+U)^2/(2*Amin))/Real.sqrt (2*Real.pi*Amax)) ≤
      ∫ ω, I ω*gaussianPDFReal (m ω) (A ω) z ∂μ := by
  let D := Real.exp (-(|z|+U)^2/(2*Amin))/Real.sqrt (2*Real.pi*Amax)
  have hD : 0 ≤ D := by positivity
  let G := fun ω => I ω*gaussianPDFReal (m ω) (A ω) z
  have hG : 0 ≤ᵐ[μ] G := hI.mono fun ω hω => mul_nonneg hω (gaussianPDFReal_nonneg _ _ _)
  calc
    _ ≤ μ.real event*(i₀*D) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hMass (mul_nonneg hi₀ hD)
    _ = ∫ _ in event, i₀*D ∂μ := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ ω in event, G ω ∂μ := by
      apply integral_mono_ae (integrable_const _) hInt.integrableOn
      filter_upwards [ae_restrict_mem hEvent] with ω hω
      obtain ⟨hi,hLo,hHi,hm⟩ := hB ω hω
      exact mul_le_mul hi (windowGaussian_density_lower_bound hMin hLo hHi hm) hD (hi₀.trans hi)
    _ ≤ _ := setIntegral_le_integral hInt hG

end DufetelleMath.MathematicalFinance
