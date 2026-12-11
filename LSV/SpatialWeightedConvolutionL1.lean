import LSV.SpatialWeightedConvolutionC1
import LSV.SpatialGaussianOccupationL1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
-- The historical signatures retain their public witnesses.
set_option linter.unusedVariables false
namespace LSV
noncomputable section

/-- Signed-kernel convolution of an integrable coefficient-law measure
is L1, with the actual kernel L1 norm. Positivity of the kernel is not
required, so this applies to its real derivatives. -/
theorem spatialWeightedConvolution_integrable_norm_le
    (μ : Measure (ℝ×ℝ)) [SFinite μ] (K f : ℝ×ℝ→ℝ)
    (hKm : Measurable K) (hKi : Integrable K volume)
    (hfm : Measurable f) (hfi : Integrable f μ) :
    Integrable (spatialWeightedConvolution μ K f) volume ∧
      (∫z,‖spatialWeightedConvolution μ K f z‖)≤
        (∫z,‖K z‖)*(∫y,‖f y‖ ∂μ) := by
  exact DufetelleMath.MeasureTheory.weightedKernelConvolution_integrable_norm_le hKi hfi

/-- Actual directional differentiation under the integral. -/
theorem spatialWeightedConvolution_fderiv_apply
    (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (hK : ContDiff ℝ 1 K)
    (hfm : Measurable f) (hfi : Integrable f μ)
    (B₀ B₁ : ℝ) (hb₀ : ∀z,‖K z‖≤B₀) (hb₁ : ∀z,‖fderiv ℝ K z‖≤B₁)
    (z v : ℝ×ℝ) :
    fderiv ℝ (spatialWeightedConvolution μ K f) z v=
      spatialWeightedConvolution μ (fun x=>fderiv ℝ K x v) f z := by
  exact DufetelleMath.MeasureTheory.weightedKernelConvolution_fderiv_apply hK hfi hb₀ hb₁ z v

/-- Measurable signed-kernel smoothing along the same occupation curve. -/
theorem spatialWeightedConvolution_variable_measurable
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (K : ℝ×(ℝ×ℝ)→ℝ) (hK : Measurable K)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f) :
    Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialWeightedConvolution
      (q w.1 : Measure (ℝ×ℝ)) (fun y=>K (w.1,y)) (fun y=>f (w.1,y)) w.2) := by
  exact DufetelleMath.MeasureTheory.weightedKernelConvolution_variable_measurable
    (narrowContinuousKernel q hq) hK hf

/-- The signed-kernel L1 estimate integrates over the genuine occupation
measure. Only the original coefficient's occupation integrability enters. -/
theorem spatialWeightedConvolution_integrable_occupation_norm_le
    (ν : Measure ℝ) [SFinite ν]
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (K : ℝ×(ℝ×ℝ)→ℝ) (hKm : Measurable K)
    (B : ℝ) (hB : 0≤B)
    (hKi : ∀ᵐt∂ν,Integrable (fun z=>K (t,z)) volume ∧ (∫z,‖K (t,z)‖)≤B)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hfm : Measurable f)
    (hf : Integrable f (ν⊗ₘ narrowContinuousKernel q hq)) :
    let G:=fun w : ℝ×(ℝ×ℝ)=>spatialWeightedConvolution (q w.1 : Measure (ℝ×ℝ))
      (fun y=>K (w.1,y)) (fun y=>f (w.1,y)) w.2
    Integrable G (ν.prod volume) ∧ (∫w,‖G w‖ ∂ν.prod volume)≤
      B*(∫w,‖f w‖ ∂(ν⊗ₘ narrowContinuousKernel q hq)) := by
  exact DufetelleMath.MeasureTheory.weightedKernelConvolution_integrable_kernel_norm_le
    ν (narrowContinuousKernel q hq) volume hKm hfm hKi hf

end
end LSV
