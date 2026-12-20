import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! Gaussian mixing of scalar exponential-moment bounds. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Probability

/-- The centered Gaussian mixing density with precision `d`. -/
noncomputable def gaussianPrecisionDensity (d x : ℝ) : ℝ :=
  Real.sqrt (d/(2*Real.pi))*Real.exp (-(d/2)*x^2)

private theorem gaussianPrecisionDensity_nonneg (d x : ℝ) : 0 ≤ gaussianPrecisionDensity d x :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)

private theorem gaussianPrecisionWeightedExponential_completeSquare
    {d A : ℝ} (hc : 0 < A+d) (z x : ℝ) :
    gaussianPrecisionDensity d x*Real.exp (x*z-x^2*A/2) =
      (Real.sqrt (d/(2*Real.pi))*Real.exp (z^2/(2*(A+d))))*
        Real.exp (-((A+d)/2)*(x+(-z/(A+d)))^2) := by
  have he : -(d/2)*x^2+(x*z-x^2*A/2) = -((A+d)/2)*(x+(-z/(A+d)))^2+z^2/(2*(A+d)) := by
    field_simp [hc.ne']
    ring
  unfold gaussianPrecisionDensity
  rw [mul_assoc,← Real.exp_add,he,Real.exp_add]
  ring

/-- Completing the square evaluates the Gaussian mixture of stochastic
exponentials at each value of the score and its integrated variance. -/
theorem integral_gaussianPrecisionDensity_exponential {d A : ℝ} (hd : 0 < d) (hA : 0 ≤ A) (z : ℝ) :
    (∫ x, gaussianPrecisionDensity d x*Real.exp (x*z-x^2*A/2)) =
      Real.sqrt (d/(A+d))*Real.exp (z^2/(2*(A+d))) := by
  let c := A+d
  let b := -z/c
  have hc : 0 < c := add_pos_of_nonneg_of_pos hA hd
  have hRep (x : ℝ) : gaussianPrecisionDensity d x*Real.exp (x*z-x^2*A/2) =
      (Real.sqrt (d/(2*Real.pi))*Real.exp (z^2/(2*c)))*Real.exp (-(c/2)*(x+b)^2) :=
    gaussianPrecisionWeightedExponential_completeSquare hc z x
  simp_rw [hRep]
  rw [integral_const_mul,
    integral_add_right_eq_self (fun x : ℝ => Real.exp (-(c/2)*x^2)) b,integral_gaussian]
  have hRoot : Real.sqrt (d/(2*Real.pi))*Real.sqrt (Real.pi/(c/2)) = Real.sqrt (d/c) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [Real.pi_ne_zero,hc.ne']
  calc
    _ = (Real.sqrt (d/(2*Real.pi))*Real.sqrt (Real.pi/(c/2)))*Real.exp (z^2/(2*c)) := by ring
    _ = _ := by rw [hRoot]

private theorem integrable_gaussianPrecisionDensity_exponential {d A : ℝ} (hd : 0 < d) (hA : 0 ≤ A) (z : ℝ) :
    Integrable (fun x => gaussianPrecisionDensity d x*Real.exp (x*z-x^2*A/2)) volume := by
  let c := A+d
  let b := -z/c
  have hc : 0 < c := add_pos_of_nonneg_of_pos hA hd
  let C := Real.sqrt (d/(2*Real.pi))*Real.exp (z^2/(2*c))
  have he (x : ℝ) : gaussianPrecisionDensity d x*Real.exp (x*z-x^2*A/2) =
      C*Real.exp (-(c/2)*(x+b)^2) := gaussianPrecisionWeightedExponential_completeSquare hc z x
  simp_rw [he]
  have h := integrable_exp_neg_mul_sq (show 0 < c/2 by positivity)
  have hShift := (measurePreserving_add_right (volume : Measure ℝ) b).integrable_comp_of_integrable h
  exact hShift.const_mul C

theorem lintegral_gaussianPrecisionDensity_exponential {d A : ℝ} (hd : 0 < d) (hA : 0 ≤ A) (z : ℝ) :
    (∫⁻ x, ENNReal.ofReal (gaussianPrecisionDensity d x*Real.exp (x*z-x^2*A/2))) =
      ENNReal.ofReal (Real.sqrt (d/(A+d))*Real.exp (z^2/(2*(A+d)))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPrecisionDensity_exponential hd hA z),
    integral_gaussianPrecisionDensity_exponential hd hA]
  exact ae_of_all _ fun x => mul_nonneg (gaussianPrecisionDensity_nonneg d x) (Real.exp_nonneg _)

/-- An exponential martingale moment budget gives the Gaussian-mixture
moment estimate by Tonelli, with no restriction on the correlation. -/
theorem lintegral_gaussianMixedScore_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {A Z : Ω → ℝ} (hA : Measurable A) (hZ : Measurable Z)
    (hNonneg : ∀ᵐ ω ∂μ, 0 ≤ A ω) {d : ℝ} (hd : 0 < d)
    (hExp : ∀ x : ℝ, (∫⁻ ω, ENNReal.ofReal (Real.exp (x*Z ω-x^2*A ω/2)) ∂μ) ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal (Real.sqrt (d/(A ω+d))*Real.exp ((Z ω)^2/(2*(A ω+d)))) ∂μ) ≤ 1 := by
  let f (ω : Ω) (x : ℝ) :=
    ENNReal.ofReal (gaussianPrecisionDensity d x*Real.exp (x*Z ω-x^2*A ω/2))
  have hMeas : AEMeasurable (Function.uncurry f) (μ.prod volume) := by
    dsimp only [f,Function.uncurry,gaussianPrecisionDensity]
    fun_prop
  have hEq : (fun ω => ∫⁻ x, f ω x) =ᵐ[μ]
      fun ω => ENNReal.ofReal (Real.sqrt (d/(A ω+d))*Real.exp ((Z ω)^2/(2*(A ω+d)))) :=
    hNonneg.mono fun ω hω => lintegral_gaussianPrecisionDensity_exponential hd hω (Z ω)
  rw [← lintegral_congr_ae hEq,lintegral_lintegral_swap hMeas]
  have hUnit : (∫⁻ x, ENNReal.ofReal (gaussianPrecisionDensity d x)) = 1 := by
    simpa only [zero_mul,mul_zero,zero_div,sub_self,sub_zero,add_zero,zero_add,zero_pow (by decide : (2 : ℕ) ≠ 0),Real.exp_zero,mul_one,
      div_self hd.ne',Real.sqrt_one,ENNReal.ofReal_one] using
      lintegral_gaussianPrecisionDensity_exponential hd (show (0 : ℝ) ≤ 0 from le_rfl) 0
  rw [← hUnit]
  apply lintegral_mono
  intro x
  have hStep : (∫⁻ ω, f ω x ∂μ) =
      ENNReal.ofReal (gaussianPrecisionDensity d x)*
        (∫⁻ ω, ENNReal.ofReal (Real.exp (x*Z ω-x^2*A ω/2)) ∂μ) := by
    simp_rw [f,ENNReal.ofReal_mul (gaussianPrecisionDensity_nonneg d x)]
    exact lintegral_const_mul _ (by fun_prop)
  change (∫⁻ ω, f ω x ∂μ) ≤ ENNReal.ofReal (gaussianPrecisionDensity d x)
  calc
    _ = _ := hStep
    _ ≤ ENNReal.ofReal (gaussianPrecisionDensity d x)*1 := by gcongr; exact hExp x
    _ = _ := mul_one _

end DufetelleMath.Probability
