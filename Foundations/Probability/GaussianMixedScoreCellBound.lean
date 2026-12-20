import Foundations.Probability.GaussianExponentialMomentMixture

/-! A variance-band exponential bound for the self-normalized score. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Probability

private theorem scoreCell_integrand_le {d A z : ℝ} (hd : 0 < d) (hLow : d ≤ A) (hHigh : A ≤ 2*d) :
    Real.exp (z^2/(4*A)) ≤ Real.sqrt 3*
      (Real.sqrt (d/(A+d))*Real.exp (z^2/(2*(A+d)))) := by
  have hA : 0 < A := hd.trans_le hLow
  have hs : (1/3 : ℝ) ≤ d/(A+d) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hMul : 1 ≤ Real.sqrt 3*Real.sqrt (d/(A+d)) := calc
    _ = Real.sqrt 3*Real.sqrt (1/3 : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _)
  have hExp : Real.exp (z^2/(4*A)) ≤ Real.exp (z^2/(2*(A+d))) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  exact (hExp.trans ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hMul (Real.exp_nonneg _)))).trans_eq
    (mul_assoc _ _ _)

/-- Restricting the Gaussian-mixture estimate to a single positive dyadic
variance band gives the exact `√3` budget at rate one quarter. -/
theorem lintegral_scoreCell_le_sqrt_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {A Z : Ω → ℝ} (hA : Measurable A) (hZ : Measurable Z)
    (hNonneg : ∀ᵐ ω ∂μ, 0 ≤ A ω) {d : ℝ} (hd : 0 < d)
    (hExp : ∀ x : ℝ, (∫⁻ ω, ENNReal.ofReal (Real.exp (x*Z ω-x^2*A ω/2)) ∂μ) ≤ 1) :
    (∫⁻ ω in {ω | d ≤ A ω ∧ A ω ≤ 2*d}, ENNReal.ofReal (Real.exp ((Z ω)^2/(4*A ω))) ∂μ) ≤
      ENNReal.ofReal (Real.sqrt 3) := by
  let band := {ω | d ≤ A ω ∧ A ω ≤ 2*d}
  let G (ω : Ω) := ENNReal.ofReal (Real.sqrt (d/(A ω+d))*Real.exp ((Z ω)^2/(2*(A ω+d))))
  have hM : MeasurableSet band :=
    (measurableSet_le measurable_const hA).inter (measurableSet_le hA measurable_const)
  have he : ∀ᵐ ω ∂μ.restrict band,
      ENNReal.ofReal (Real.exp ((Z ω)^2/(4*A ω))) ≤ ENNReal.ofReal (Real.sqrt 3)*G ω := by
    filter_upwards [ae_restrict_mem hM] with ω hω
    dsimp only [band,mem_setOf_eq] at hω
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (scoreCell_integrand_le hd hω.1 hω.2)
  calc
    _ ≤ ∫⁻ ω in band, ENNReal.ofReal (Real.sqrt 3)*G ω ∂μ := lintegral_mono_ae he
    _ = ENNReal.ofReal (Real.sqrt 3)*(∫⁻ ω in band, G ω ∂μ) := lintegral_const_mul _ (by dsimp only [G]; fun_prop)
    _ ≤ ENNReal.ofReal (Real.sqrt 3)*1 := by
      gcongr
      exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
        (lintegral_gaussianMixedScore_le_one hA hZ hNonneg hd hExp)
    _ = _ := mul_one _

end DufetelleMath.Probability
