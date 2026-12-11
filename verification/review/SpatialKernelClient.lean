import DufetelleMath.MeasureTheory

open MeasureTheory ProbabilityTheory Lean Elab Command
open DufetelleMath.MeasureTheory
open scoped ContDiff

run_cmd do
  let models := (← getEnv).allImportedModuleNames.filter fun name => (`LSV).isPrefixOf name
  unless models.isEmpty do
    throwError m!"The spatial kernel client loaded LSV modules: {models.toList}"

-- The integrated bound applies in dimension three for a translation-invariant target.
example (μ ν : Measure ((ℝ × ℝ) × ℝ)) [SFinite μ] [SFinite ν] [ν.IsAddRightInvariant]
    {K f : ((ℝ × ℝ) × ℝ) → ℝ} (hK : Integrable K ν) (hf : Integrable f μ) :
    Integrable (weightedKernelConvolution μ K f) ν ∧
      (∫ x, ‖weightedKernelConvolution μ K f x‖ ∂ν) ≤
        (∫ x, ‖K x‖ ∂ν) * (∫ y, ‖f y‖ ∂μ) :=
  weightedKernelConvolution_integrable_norm_le hK hf

-- A merely measurable kernel with a discrete parameter suffices.
example (κ : Kernel ℕ (ℝ × ℝ)) [IsSFiniteKernel κ]
    {K f : ℕ × (ℝ × ℝ) → ℝ} (hK : Measurable K) (hf : Measurable f) :
    Measurable (fun w : ℕ × (ℝ × ℝ) => weightedKernelConvolution (κ w.1)
      (fun z => K (w.1, z)) (fun y => f (w.1, y)) w.2) :=
  weightedKernelConvolution_variable_measurable κ hK hf

#check @weightedKernelConvolution_hasFDerivAt
#check @weightedKernelConvolutionDerivative_continuous
#check @weightedKernelConvolution_contDiff_one
#check @weightedKernelConvolution_fderiv_bound
#check @weightedKernelConvolution_fderiv_apply
#check @weightedKernelConvolution_integrable_kernel_norm_le
