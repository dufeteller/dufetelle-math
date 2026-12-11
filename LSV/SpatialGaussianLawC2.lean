import LSV.SpatialGaussianJetPairing
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import DufetelleMath.MeasureTheory.WeightedKernelConvolutionRegularity

open MeasureTheory ProbabilityTheory Set Filter Module
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- In the plane, genuine C1 partial derivatives give genuine C2
regularity; the derivative is reconstructed in the two coordinate directions. -/
theorem spatial_contDiff_two_of_partials (f : ℝ × ℝ → ℝ)
    (hf : Differentiable ℝ f) (hx : ContDiff ℝ 1 (partialX f))
    (hy : ContDiff ℝ 1 (partialY f)) : ContDiff ℝ 2 f :=
  DufetelleMath.Analysis.contDiff_succ_of_real_prod_fderiv (n := (1 : ℕ∞ω))
    (by simp) hf hx hy

set_option linter.unusedVariables false in
/-- Second-order regularity follows from bounds on the kernel and its derivatives.
The original signed weight only needs to be integrable for this argument. -/
theorem spatialGaussianLawWeight_contDiff_two (μ : ProbabilityMeasure (ℝ × ℝ))
    (A : ℝ) (hA : 0 < A) (f : ℝ × ℝ → ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ × ℝ))) :
    ContDiff ℝ 2 (spatialGaussianLawWeight μ A f) := by
  obtain ⟨B, _, hB⟩ := spatialGaussianTensor_uniform_C1_bound A A hA
  have hAA : A ∈ Icc A A := ⟨le_rfl, le_rfl⟩
  have hx : (fun x => fderiv ℝ (spatialGaussianTensor A 0 0) x (1, 0)) =
      spatialGaussianTensor A 1 0 :=
    spatialGaussianTensor_partialX_shift A hA 0 0
  have hy : (fun x => fderiv ℝ (spatialGaussianTensor A 0 0) x (0, 1)) =
      spatialGaussianTensor A 0 1 :=
    spatialGaussianTensor_partialY_shift A hA 0 0
  change ContDiff ℝ 2 (DufetelleMath.MeasureTheory.weightedKernelConvolution
    (μ : Measure (ℝ × ℝ)) (spatialGaussianKernel A) f)
  rw [spatialGaussianKernel_eq_tensor A hA]
  refine DufetelleMath.MeasureTheory.weightedKernelConvolution_contDiff_two
    (Basis.finTwoProd ℝ) ((spatialGaussianTensor_contDiff A 0 0).of_le (by simp)) hfi
    (fun z => (hB A hAA 0 0 z).1) (fun z => (hB A hAA 0 0 z).2) ?_ ?_
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [Basis.finTwoProd_zero, hx]
      exact (spatialGaussianTensor_contDiff A 1 0).of_le (by simp)
    · rw [Basis.finTwoProd_one, hy]
      exact (spatialGaussianTensor_contDiff A 0 1).of_le (by simp)
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [Basis.finTwoProd_zero, hx]
      exact ⟨B, fun z => (hB A hAA 1 0 z).2⟩
    · rw [Basis.finTwoProd_one, hy]
      exact ⟨B, fun z => (hB A hAA 0 1 z).2⟩

theorem spatialGaussianLawDensity_contDiff_two (μ : ProbabilityMeasure (ℝ × ℝ))
    (A : ℝ) (hA : 0 < A) : ContDiff ℝ 2 (spatialGaussianLawDensity μ A) :=
  spatialGaussianLawWeight_contDiff_two μ A hA (fun _ => 1) measurable_const (integrable_const 1)

theorem spatialGaussianConditionalWeight_contDiff_two (μ : ProbabilityMeasure (ℝ × ℝ))
    (A : ℝ) (hA : 0 < A) (f : ℝ × ℝ → ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ × ℝ))) :
    ContDiff ℝ 2 (spatialGaussianConditionalWeight μ A f) :=
  (spatialGaussianLawWeight_contDiff_two μ A hA f hfm hfi).div
    (spatialGaussianLawDensity_contDiff_two μ A hA)
    (fun z => (spatialGaussianLawDensity_positive μ A hA z).ne')

/-- One common bound for the values and first Fréchet derivatives of
ALL six real jets. In particular, this bounds both rows of the Hessian.
The dependence on the original signed weight remains linear in its L1 norm. -/
theorem spatialGaussianLawWeight_jet_uniform_C1_bound (lo hi : ℝ) (hlo : 0 < lo) :
    ∃B : ℝ, 0 ≤ B ∧ ∀(μ : ProbabilityMeasure (ℝ × ℝ)) (A : ℝ), A ∈ Icc lo hi →
      ∀f : ℝ × ℝ → ℝ, Measurable f → Integrable f (μ : Measure (ℝ × ℝ)) →
      ∀i : Fin 6, ∀z,
        ‖spatialTestJet (spatialGaussianLawWeight μ A f) i z‖ ≤
          B * (∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) ∧
        ‖fderiv ℝ (spatialTestJet (spatialGaussianLawWeight μ A f) i) z‖ ≤
          B * (∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) := by
  obtain ⟨B, hB, hb⟩ := spatialGaussianTensor_uniform_C1_bound lo hi hlo
  refine ⟨B, hB, ?_⟩
  intro μ A hA f hfm hfi i z
  rw [spatialGaussianLawWeight_jet μ A (hlo.trans_le hA.1) f hfm hfi i]
  let K := spatialGaussianJet A i
  have hK : ContDiff ℝ 1 K :=
    (spatialGaussianTensor_contDiff A _ _).of_le (by simp)
  have hK0 (y : ℝ × ℝ) : ‖K y‖ ≤ B := (hb A hA _ _ y).1
  have hK1 (y : ℝ × ℝ) : ‖fderiv ℝ K y‖ ≤ B := (hb A hA _ _ y).2
  constructor
  · exact DufetelleMath.MeasureTheory.norm_weightedKernelConvolution_le hfi hK0 z
  · exact spatialWeightedConvolution_fderiv_bound _ K f hK hfm hfi B B hK0 hK1 z

end
end LSV
