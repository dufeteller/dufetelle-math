import DufetelleMath.StochasticCalculus

open MeasureTheory Set Lean Elab Command
open DufetelleMath.Probability DufetelleMath.StochasticCalculus

run_cmd do
  let models := (← getEnv).allImportedModuleNames.filter fun name => (`LSV).isPrefixOf name
  unless models.isEmpty do
    throwError m!"The stochastic calculus client loaded LSV modules: {models.toList}"

-- This interval starts at 1 and the measure may have arbitrary finite mass.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {b : ℝ} (hab : 1 ≤ b) (ℱ : Filtration (Icc (1 : ℝ) b) inferInstance)
    (M U : Icc (1 : ℝ) b → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hMp : IsStronglyProgressive ℱ M) (hU : IsStronglyProgressive ℱ U)
    (K : ℝ) (hb : ∀ᵐ u ∂μ, ∀ t, ‖M t u‖ ≤ K)
    (hi : Integrable (fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2)
      ((volume.restrict (Ioc 1 b)).prod μ)) :
    Martingale (martingalePrimitiveProduct hab M U) ℱ μ :=
  martingalePrimitiveProduct_martingale_of_progressive hab μ ℱ M hM hMp K hb U hU hi

#check @progressive_integrable_mul_bounded_process
#check @progressive_integrable_mul_bounded_martingale
#check @martingalePrimitiveProduct_integrable_setIntegral_of_progressive
#check @martingalePrimitiveProduct_integrable_setIntegral
#check @martingalePrimitiveProduct_martingale
