import DufetelleMath.MathematicalFinance.CIRCellVarianceMoments
import Foundations.Probability.GaussianMixedScoreDyadicBound

/-! Published Heston self-normalized score budget from the factor's time marginals. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The factor mean and inverse-factor moment on one half-year cell,
together with the actual unit exponential noise estimate, give the
published dyadic score constant. -/
theorem lintegral_hestonHalfYearCellScore_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℝ} (hLength : b-a = 1/2) (Y : ℝ → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y))
    (hPos : ∀ᵐ r ∂volume.restrict (Ioc a b), ∀ᵐ w ∂μ, 0 < Y r w)
    (hMean : ∀ᵐ r ∂volume.restrict (Ioc a b), Integrable (Y r) μ ∧ (∫ w, Y r w ∂μ) = 1/25)
    (hInverse : ∀ᵐ r ∂volume.restrict (Ioc a b),
      Integrable (fun w => (Y r w)⁻¹) μ ∧ (∫ w, (Y r w)⁻¹ ∂μ) ≤ 50)
    (Z : Ω → ℝ) (hZ : Measurable Z)
    (hExp : ∀ c : ℝ, (∫⁻ w, ENNReal.ofReal (Real.exp (c*Z w-c^2*(∫ r in a..b, Y r w)/2)) ∂μ) ≤ 1) :
    let A (w : Ω) := ∫ r in a..b, Y r w
    (∀ᵐ w ∂μ, 0 < A w) ∧
      (∫⁻ w, ENNReal.ofReal (Real.exp ((Z w)^2/(8*A w))) ∂μ) ≤ ENNReal.ofReal hestonDyadicScoreBound := by
  intro A
  obtain ⟨hA,hPositive,hDirect,hInv⟩ := hestonHalfYearCellVariance_budgets μ hLength Y hY hPos hMean hInverse
  exact ⟨hPositive,DufetelleMath.Probability.lintegral_gaussianMixedScore_dyadic_le
    hA hZ hPositive (by norm_num : (0 : ℝ) < 1/50) hDirect.le hInv hExp⟩

end DufetelleMath.MathematicalFinance
