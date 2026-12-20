import DufetelleMath.MathematicalFinance.HestonBidiskMomentEnvelope

/-! Positive exponential moments of the CIR time integral from its normalized noise. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The nonnegative CIR endpoint and the normalized exponential budget at
its diffusion coefficient bound a positive exponential of the total variance. -/
theorem lintegral_cirIntegratedVariance_exp_le_of_noise_budget
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y A Z : Ω → ℝ}
    {κ θ ξ T y₀ r : ℝ} (hr : r ≤ κ-ξ^2/2)
    (hY : ∀ᵐ w ∂μ, 0 ≤ Y w) (hA : ∀ᵐ w ∂μ, 0 ≤ A w)
    (hSDE : ∀ᵐ w ∂μ, Y w = y₀+κ*θ*T-κ*A w+ξ*Z w)
    (hMeas : AEMeasurable (fun w => ENNReal.ofReal (Real.exp (ξ*Z w-ξ^2*A w/2))) μ)
    (hNoise : (∫⁻ w, ENNReal.ofReal (Real.exp (ξ*Z w-ξ^2*A w/2)) ∂μ) ≤ 1) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (r*A w)) ∂μ) ≤ ENNReal.ofReal (Real.exp (y₀+κ*θ*T)) := by
  let C := ENNReal.ofReal (Real.exp (y₀+κ*θ*T))
  let F (w : Ω) := ENNReal.ofReal (Real.exp (ξ*Z w-ξ^2*A w/2))
  have hDom : ∀ᵐ w ∂μ, ENNReal.ofReal (Real.exp (r*A w)) ≤ C*F w := by
    filter_upwards [hY,hA,hSDE] with w hy ha he
    dsimp only [C,F]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    calc
      r*A w ≤ (κ-ξ^2/2)*A w := mul_le_mul_of_nonneg_right hr ha
      _ = y₀+κ*θ*T+(ξ*Z w-ξ^2*A w/2)-Y w := by rw [he]; ring
      _ ≤ y₀+κ*θ*T+(ξ*Z w-ξ^2*A w/2) := sub_le_self _ hy
  calc
    _ ≤ ∫⁻ w, C*F w ∂μ := lintegral_mono_ae hDom
    _ = C*(∫⁻ w, F w ∂μ) := lintegral_const_mul'' _ hMeas
    _ ≤ C*1 := by gcongr
    _ = _ := mul_one _

/-- The two Heston cell variances meet the published exponential moment budget
when their sum is the total CIR variance and the noise has its unit budget. -/
theorem lintegral_hestonBidiskIntegratedVariance_le_of_noise_budget
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y A₁ A₂ Z : Ω → ℝ}
    (hY : ∀ᵐ w ∂μ, 0 ≤ Y w) (hA : ∀ᵐ w ∂μ, 0 ≤ A₁ w+A₂ w)
    (hSDE : ∀ᵐ w ∂μ, Y w = 1/25+2*(1/25)-2*(A₁ w+A₂ w)+(1/5)*Z w)
    (hZ : Measurable Z) (hA₁ : Measurable A₁) (hA₂ : Measurable A₂)
    (hNoise : (∫⁻ w, ENNReal.ofReal (Real.exp ((1/5)*Z w-(1/5)^2*(A₁ w+A₂ w)/2)) ∂μ) ≤ 1) :
    (∫⁻ w, ENNReal.ofReal (Real.exp
      (3*hestonBidiskMomentRate*(1+4/25)^2*(A₁ w+A₂ w))) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((1/25 : ℝ)+2*(1/25 : ℝ))) := by
  have hr : 3*hestonBidiskMomentRate*(1+4/25)^2 ≤ 2-(1/5 : ℝ)^2/2 :=
    heston_price_bidisk_moment_budget.2.le
  have hMeas : AEMeasurable (fun w => ENNReal.ofReal
      (Real.exp ((1/5)*Z w-(1/5)^2*(A₁ w+A₂ w)/2))) μ := by
    refine Measurable.aemeasurable ?_
    fun_prop
  simpa only [mul_one] using lintegral_cirIntegratedVariance_exp_le_of_noise_budget
    (T := 1) (θ := 1/25) (y₀ := 1/25) hr hY hA (by simpa only [mul_one] using hSDE) hMeas hNoise

end DufetelleMath.MathematicalFinance
