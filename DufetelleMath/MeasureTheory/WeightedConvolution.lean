import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Smoothing real measures by convolution against a real kernel. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Convolution Topology

namespace DufetelleMath.MeasureTheory

noncomputable section

/-- Smooth a weighted measure by averaging translates of the kernel. -/
def weightedConvolution (μ : Measure ℝ) (K f : ℝ → ℝ) : ℝ → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] K

theorem weightedConvolution_apply (μ : Measure ℝ) (K f : ℝ → ℝ) (x : ℝ) :
    weightedConvolution μ K f x = ∫ y, K (x - y) * f y ∂μ := by
  simp only [weightedConvolution, MeasureTheory.convolution_mul, mul_comm]

/-- At each spatial point, a translated bounded kernel is integrable against an L¹ weight. -/
theorem weightedConvolution_slice_integrable
    {μ : Measure ℝ} {K f : ℝ → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (hf : Integrable f μ) (x : ℝ) :
    Integrable (fun y => K (x - y) * f y) μ := by
  obtain ⟨C, hC⟩ := hK.bounded_above_of_compact_support hKc
  exact hf.bdd_mul ((hK.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable)
    (ae_of_all _ fun y => hC (x - y))

/-- Differentiate the kernel under the measure integral. -/
theorem weightedConvolution_hasDerivAt
    {μ : Measure ℝ} {K f : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hf : Integrable f μ) (x : ℝ) :
    HasDerivAt (weightedConvolution μ K f) (weightedConvolution μ (deriv K) f x) x := by
  have hd : ContDiff ℝ ∞ (deriv K) := hK.deriv'
  obtain ⟨C, hC⟩ := hd.continuous.bounded_above_of_compact_support hKc.deriv
  rw [show weightedConvolution μ K f = (fun u => ∫ y, K (u - y) * f y ∂μ) from
    funext (weightedConvolution_apply μ K f), weightedConvolution_apply]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => K (u - y) * f y) (F' := fun u y => deriv K (u - y) * f y)
    (μ := μ) (bound := fun y => C * ‖f y‖) (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall fun u =>
      ((hK.continuous.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable.mul
        hf.aestronglyMeasurable))
    (weightedConvolution_slice_integrable hK.continuous hKc hf x)
    ((hd.continuous.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (ae_of_all _ fun y u _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC (u - y)) (norm_nonneg _))
    (hf.norm.const_mul C) ?_).2
  exact ae_of_all _ (fun y u _ => by
    simpa only [Function.comp_def, mul_one, id_eq] using
      (((hK.differentiable (by simp) (u - y)).hasDerivAt.comp u
        ((hasDerivAt_id u).sub_const y)).mul_const (f y)))

theorem weightedConvolution_contDiff
    {μ : Measure ℝ} {K f : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hf : Integrable f μ) : ContDiff ℝ ∞ (weightedConvolution μ K f) := by
  have hs (n : ℕ) (J : ℝ → ℝ) (hj : ContDiff ℝ ∞ J) (hjc : HasCompactSupport J) :
      ContDiff ℝ n (weightedConvolution μ J f) := by
    induction n generalizing J with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
        (weightedConvolution_hasDerivAt hj hjc hf x).continuousAt)
    | succ n ih =>
      rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
      refine ⟨fun x => (weightedConvolution_hasDerivAt hj hjc hf x).differentiableAt, by simp, ?_⟩
      rw [show deriv (weightedConvolution μ J f) = weightedConvolution μ (deriv J) f from
        funext fun x => (weightedConvolution_hasDerivAt hj hjc hf x).deriv]
      exact ih _ hj.deriv' hjc.deriv
  exact contDiff_infty.mpr (fun n => hs n K hK hKc)

/-- The spatial mass is the product of the kernel mass and the weighted measure mass. -/
theorem weightedConvolution_integrable_mass {μ : Measure ℝ} [SFinite μ] {K f : ℝ → ℝ}
    (hK : Integrable K volume) (hf : Integrable f μ) :
    Integrable (weightedConvolution μ K f) ∧
      (∫ x, weightedConvolution μ K f x) = (∫ x, K x) * (∫ y, f y ∂μ) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  exact ⟨(hf.convolution_integrand L hK).integral_prod_left,
    (integral_convolution L hf hK).trans (mul_comm _ _)⟩

/-- Integrating the translated kernel against a measurable family preserves joint measurability. -/
theorem weightedConvolution_joint_measurable
    {α : Type*} [MeasurableSpace α] (κ : Kernel (α × ℝ) ℝ) [IsSFiniteKernel κ]
    {K : ℝ → ℝ} (hK : Measurable K) {f : α × ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun z : α × ℝ => weightedConvolution (κ z) K (fun y => f (z.1, y)) z.2) := by
  simp only [weightedConvolution_apply]
  have hm : Measurable (fun z : (α × ℝ) × ℝ => K (z.1.2 - z.2) * f (z.1.1, z.2)) :=
    (hK.comp (measurable_fst.snd.sub measurable_snd)).mul
      (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

end
end DufetelleMath.MeasureTheory
