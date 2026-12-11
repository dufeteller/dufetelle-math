import LSV.SpatialGaussianLawSmoothing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import DufetelleMath.MeasureTheory.WeightedKernelConvolution

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
-- The historical signatures keep their public measurability witnesses.
set_option linter.unusedVariables false
namespace LSV
noncomputable section

def spatialWeightedConvolution (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  ∫y,K (z-y)*f y ∂μ

def spatialWeightedConvolutionDerivative (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ)
    (z : ℝ×ℝ) : (ℝ×ℝ)→L[ℝ]ℝ :=
  ∫y,f y • fderiv ℝ K (z-y) ∂μ

theorem spatialWeightedConvolution_hasFDerivAt
    (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (hK : ContDiff ℝ 1 K)
    (hfm : Measurable f) (hfi : Integrable f μ)
    (B₀ B₁ : ℝ) (hb₀ : ∀z,‖K z‖≤B₀) (hb₁ : ∀z,‖fderiv ℝ K z‖≤B₁)
    (z : ℝ×ℝ) : HasFDerivAt (spatialWeightedConvolution μ K f)
      (spatialWeightedConvolutionDerivative μ K f z) z := by
  exact DufetelleMath.MeasureTheory.weightedKernelConvolution_hasFDerivAt hK hfi hb₀ hb₁ z

theorem spatialWeightedConvolutionDerivative_continuous
    (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (hK : ContDiff ℝ 1 K)
    (hfm : Measurable f) (hfi : Integrable f μ)
    (B : ℝ) (hb : ∀z,‖fderiv ℝ K z‖≤B) :
    Continuous (spatialWeightedConvolutionDerivative μ K f) := by
  exact DufetelleMath.MeasureTheory.weightedKernelConvolutionDerivative_continuous hK hfi hb

/-- Genuine C¹ regularity of an integral against a possibly singular law;
only L¹ of the original coefficient is required. -/
theorem spatialWeightedConvolution_contDiff_one
    (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (hK : ContDiff ℝ 1 K)
    (hfm : Measurable f) (hfi : Integrable f μ)
    (B₀ B₁ : ℝ) (hb₀ : ∀z,‖K z‖≤B₀) (hb₁ : ∀z,‖fderiv ℝ K z‖≤B₁) :
    ContDiff ℝ 1 (spatialWeightedConvolution μ K f) := by
  exact DufetelleMath.MeasureTheory.weightedKernelConvolution_contDiff_one hK hfi hb₀ hb₁

theorem spatialWeightedConvolution_fderiv_bound
    (μ : Measure (ℝ×ℝ)) (K f : ℝ×ℝ→ℝ) (hK : ContDiff ℝ 1 K)
    (hfm : Measurable f) (hfi : Integrable f μ)
    (B₀ B₁ : ℝ) (hb₀ : ∀z,‖K z‖≤B₀) (hb₁ : ∀z,‖fderiv ℝ K z‖≤B₁)
    (z : ℝ×ℝ) :
    ‖fderiv ℝ (spatialWeightedConvolution μ K f) z‖≤B₁*(∫y,‖f y‖ ∂μ) := by
  exact DufetelleMath.MeasureTheory.weightedKernelConvolution_fderiv_bound hK hfi hb₀ hb₁ z

end
end LSV
