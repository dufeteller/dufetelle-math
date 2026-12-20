import DufetelleMath.MathematicalFinance.CIRStationaryCenteredEnergy

/-! The additional perturbed diffusion current has zero factor boundary trace. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A bounded diffusion perturbation preserves the zero boundary trace
of the gamma current on finite-energy differentiable profiles. -/
theorem tendsto_zero_cir_perturbed_diffusion_flux_of_energy
    {ν rate T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hT : 0 < T)
    {f fy q : ℝ → ℝ} (hf : Measurable f) (hfy : Measurable fy)
    (hDerivative : ∀ y ∈ Ioc 0 T, HasDerivAt f (fy y) y)
    (hEnergy : IntegrableOn (fun y => gammaPDFReal ν rate y*(f y)^2) (Ioo 0 T))
    (hGrad : IntegrableOn (fun y => gammaPDFReal ν rate y*(y*(fy y)^2)) (Ioo 0 T))
    {C : ℝ} (hBound : ∀ y ∈ Ioo 0 T, ‖q y‖ ≤ C) :
    Tendsto (fun y => y*gammaPDFReal ν rate y*q y*f y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let F (y : ℝ) := y*gammaPDFReal ν rate y*f y
  let G (y : ℝ) := y*gammaPDFReal ν rate y*q y*f y
  have hf₀ : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_cir_diffusion_flux_of_energy hν hr hT hf hfy hDerivative hEnergy hGrad
  have hNorm : Tendsto (fun y => ‖F y‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [norm_zero] using hf₀.norm
  have hUpper : Tendsto (fun y => C*‖F y‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hNorm.const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hUpper
  filter_upwards [Ioo_mem_nhdsGT hT] with y hy
  have h : G y = q y*F y := by dsimp only [G,F]; ring
  exact (congrArg norm h).trans_le ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hBound y hy) (norm_nonneg _)))

end DufetelleMath.MathematicalFinance
