import DufetelleMath.Analysis.FiniteBasisDerivatives
import DufetelleMath.MeasureTheory.WeightedKernelConvolution

/-! Pointwise bounds and second-order regularity for weighted kernel convolution. -/

open MeasureTheory
open scoped ContDiff

namespace DufetelleMath.MeasureTheory

noncomputable section

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]

/-- A uniform kernel bound controls the convolution by the integral of the absolute weight. -/
theorem norm_weightedKernelConvolution_le
    {μ : Measure G} {K f : G → ℝ} (hf : Integrable f μ)
    {B : ℝ} (hK : ∀ y, ‖K y‖ ≤ B) (x : G) :
    ‖weightedKernelConvolution μ K f x‖ ≤ B * ∫ y, ‖f y‖ ∂μ := by
  rw [weightedKernelConvolution, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.norm.const_mul B)
  exact ae_of_all _ (fun y => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (hK (x - y)) (norm_nonneg (f y))))

variable [BorelSpace G] [SecondCountableTopology G] [NormedSpace ℝ G]

/-- A bounded kernel with bounded first derivative gives a twice continuously differentiable
weighted convolution if its derivatives along a finite basis are C¹ with bounded derivatives. -/
theorem weightedKernelConvolution_contDiff_two
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ G)
    {μ : Measure G} {K f : G → ℝ} (hK : ContDiff ℝ 1 K) (hf : Integrable f μ)
    {B₀ B₁ : ℝ} (hb₀ : ∀ x, ‖K x‖ ≤ B₀) (hb₁ : ∀ x, ‖fderiv ℝ K x‖ ≤ B₁)
    (hdir : ∀ i, ContDiff ℝ 1 (fun x => fderiv ℝ K x (b i)))
    (hdirBound : ∀ i, ∃ B, ∀ x, ‖fderiv ℝ (fun y => fderiv ℝ K y (b i)) x‖ ≤ B) :
    ContDiff ℝ 2 (weightedKernelConvolution μ K f) := by
  apply DufetelleMath.Analysis.contDiff_succ_of_fderiv_basis
    (n := (1 : ℕ∞ω)) b (by simp) (fun x =>
      (weightedKernelConvolution_hasFDerivAt hK hf hb₀ hb₁ x).differentiableAt)
  intro i
  simp_rw [weightedKernelConvolution_fderiv_apply hK hf hb₀ hb₁]
  obtain ⟨B, hB⟩ := hdirBound i
  exact weightedKernelConvolution_contDiff_one (hdir i) hf (B₀ := B₁ * ‖b i‖)
    (fun x => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hb₁ x) (norm_nonneg _))) hB

end
end DufetelleMath.MeasureTheory
