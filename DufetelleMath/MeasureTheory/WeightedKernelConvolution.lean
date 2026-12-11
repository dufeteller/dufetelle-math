import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convolution
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Weighted convolution with a real kernel on a normed additive group. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Convolution Topology

namespace DufetelleMath.MeasureTheory

noncomputable section

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- Integrate a translated kernel against a real weight and a measure on the source space. -/
def weightedKernelConvolution (μ : Measure G) (K f : G → ℝ) (x : G) : ℝ :=
  ∫ y, K (x - y) * f y ∂μ

/-- An integrable kernel and weight give an L¹ convolution on a translation-invariant measure. -/
theorem weightedKernelConvolution_integrable_norm_le
    {μ ν : Measure G} [SFinite μ] [SFinite ν] [ν.IsAddRightInvariant]
    {K f : G → ℝ} (hK : Integrable K ν) (hf : Integrable f μ) :
    Integrable (weightedKernelConvolution μ K f) ν ∧
      (∫ x, ‖weightedKernelConvolution μ K f x‖ ∂ν) ≤
        (∫ x, ‖K x‖ ∂ν) * (∫ y, ‖f y‖ ∂μ) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let F : G × G → ℝ := fun w => K (w.1 - w.2) * f w.2
  have hi : Integrable F (ν.prod μ) :=
    (hf.convolution_integrand L hK).congr (ae_of_all _ fun w => mul_comm _ _)
  have hc : Integrable (weightedKernelConvolution μ K f) ν := hi.integral_prod_left
  refine ⟨hc, ?_⟩
  calc
    _ ≤ ∫ x, ∫ y, ‖F (x, y)‖ ∂μ ∂ν :=
      integral_mono hc.norm hi.norm.integral_prod_left (fun x => norm_integral_le_integral_norm _)
    _ = (∫ y, ‖f y‖ ∂μ) * (∫ x, ‖K x‖ ∂ν) := by
      simpa only [F, norm_mul, L, convolution_mul, ContinuousLinearMap.mul_apply', mul_comm] using (integral_convolution L hf.norm hK.norm)
    _ = _ := mul_comm _ _

section Derivative

variable [NormedSpace ℝ G]

/-- The averaged Fréchet derivative, with the same weight as the convolution. -/
def weightedKernelConvolutionDerivative (μ : Measure G) (K f : G → ℝ)
    (x : G) : G →L[ℝ] ℝ :=
  ∫ y, f y • fderiv ℝ K (x - y) ∂μ

/-- A uniformly bounded first derivative can be passed under the weighted integral. -/
theorem weightedKernelConvolution_hasFDerivAt
    {μ : Measure G} {K f : G → ℝ} (hK : ContDiff ℝ 1 K) (hf : Integrable f μ)
    {B₀ B₁ : ℝ} (hb₀ : ∀ x, ‖K x‖ ≤ B₀) (hb₁ : ∀ x, ‖fderiv ℝ K x‖ ≤ B₁)
    (x : G) :
    HasFDerivAt (weightedKernelConvolution μ K f) (weightedKernelConvolutionDerivative μ K f x) x := by
  have hdc : Continuous (fderiv ℝ K) := hK.continuous_fderiv one_ne_zero
  have hi : Integrable (fun y => K (x - y) * f y) μ :=
    hf.bdd_mul ((hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (fun y => hb₀ (x - y)))
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => K (z - y) * f y) (F' := fun z y => f y • fderiv ℝ K (z - y))
    (bound := fun y => B₁ * ‖f y‖) (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall (fun z => ((hK.continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable))) hi
    (hf.aestronglyMeasurable.smul (hdc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ (fun y z _ => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hb₁ (z - y)) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    (hf.norm.const_mul B₁)
  exact ae_of_all _ (fun y z _ => by
    have hh := (((hK.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp z
      ((hasFDerivAt_id z).sub_const y)).mul_const (f y)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hh)

theorem weightedKernelConvolutionDerivative_continuous
    {μ : Measure G} {K f : G → ℝ} (hK : ContDiff ℝ 1 K) (hf : Integrable f μ)
    {B : ℝ} (hb : ∀ x, ‖fderiv ℝ K x‖ ≤ B) :
    Continuous (weightedKernelConvolutionDerivative μ K f) := by
  have hdc : Continuous (fderiv ℝ K) := hK.continuous_fderiv one_ne_zero
  apply continuous_of_dominated (bound := fun y => B * ‖f y‖)
  · intro z
    exact hf.aestronglyMeasurable.smul (hdc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro z
    exact ae_of_all _ (fun y => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hb (z - y)) (norm_nonneg _)).trans_eq (mul_comm _ _))
  · exact hf.norm.const_mul B
  · exact ae_of_all _ (fun y => (hdc.comp (continuous_id.sub continuous_const)).const_smul (f y))

theorem weightedKernelConvolution_contDiff_one
    {μ : Measure G} {K f : G → ℝ} (hK : ContDiff ℝ 1 K) (hf : Integrable f μ)
    {B₀ B₁ : ℝ} (hb₀ : ∀ x, ‖K x‖ ≤ B₀) (hb₁ : ∀ x, ‖fderiv ℝ K x‖ ≤ B₁) :
    ContDiff ℝ 1 (weightedKernelConvolution μ K f) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨weightedKernelConvolutionDerivative μ K f,
    weightedKernelConvolutionDerivative_continuous hK hf hb₁,
    weightedKernelConvolution_hasFDerivAt hK hf hb₀ hb₁⟩

theorem weightedKernelConvolution_fderiv_bound
    {μ : Measure G} {K f : G → ℝ} (hK : ContDiff ℝ 1 K) (hf : Integrable f μ)
    {B₀ B₁ : ℝ} (hb₀ : ∀ x, ‖K x‖ ≤ B₀) (hb₁ : ∀ x, ‖fderiv ℝ K x‖ ≤ B₁)
    (x : G) :
    ‖fderiv ℝ (weightedKernelConvolution μ K f) x‖ ≤ B₁ * ∫ y, ‖f y‖ ∂μ := by
  rw [(weightedKernelConvolution_hasFDerivAt hK hf hb₀ hb₁ x).fderiv,
    weightedKernelConvolutionDerivative, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.norm.const_mul B₁)
  exact ae_of_all _ (fun y => by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hb₁ (x - y)) (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- The directional derivative uses the same weighted source measure and the directional kernel. -/
theorem weightedKernelConvolution_fderiv_apply
    {μ : Measure G} {K f : G → ℝ} (hK : ContDiff ℝ 1 K) (hf : Integrable f μ)
    {B₀ B₁ : ℝ} (hb₀ : ∀ x, ‖K x‖ ≤ B₀) (hb₁ : ∀ x, ‖fderiv ℝ K x‖ ≤ B₁)
    (x v : G) :
    fderiv ℝ (weightedKernelConvolution μ K f) x v =
      weightedKernelConvolution μ (fun y => fderiv ℝ K y v) f x := by
  rw [(weightedKernelConvolution_hasFDerivAt hK hf hb₀ hb₁ x).fderiv]
  have hdc := hK.continuous_fderiv one_ne_zero
  have hi : Integrable (fun y => f y • fderiv ℝ K (x - y)) μ :=
    (hf.norm.const_mul B₁).mono'
      (hf.aestronglyMeasurable.smul (hdc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (fun y => by
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (hb₁ (x - y)) (norm_nonneg _)).trans_eq (mul_comm _ _)))
  change (∫ y, f y • fderiv ℝ K (x - y) ∂μ) v = _
  rw [ContinuousLinearMap.integral_apply hi]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by simp only [smul_apply, smul_eq_mul, mul_comm])

end Derivative

theorem weightedKernelConvolution_variable_measurable
    {α : Type*} [MeasurableSpace α] (κ : Kernel α G) [IsSFiniteKernel κ]
    {K f : α × G → ℝ} (hK : Measurable K) (hf : Measurable f) :
    Measurable (fun w : α × G => weightedKernelConvolution (κ w.1)
      (fun z => K (w.1, z)) (fun y => f (w.1, y)) w.2) := by
  have hi : Measurable (fun w : (α × G) × G => K (w.1.1, w.1.2 - w.2) * f (w.1.1, w.2)) :=
    (hK.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))).mul
      (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  exact (hi.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.comap Prod.fst measurable_fst)).measurable

/-- A uniform L¹ bound on the translated kernel gives an L¹ estimate along a measure kernel. -/
theorem weightedKernelConvolution_integrable_kernel_norm_le
    {α : Type*} [MeasurableSpace α] (τ : Measure α) [SFinite τ]
    (κ : Kernel α G) [IsSFiniteKernel κ] (ν : Measure G) [SFinite ν] [ν.IsAddRightInvariant]
    {K f : α × G → ℝ} (hKm : Measurable K) (hfm : Measurable f)
    {B : ℝ} (hki : ∀ᵐ t ∂τ, Integrable (fun z => K (t, z)) ν ∧ (∫ z, ‖K (t, z)‖ ∂ν) ≤ B)
    (hf : Integrable f (τ ⊗ₘ κ)) :
    let H := fun w : α × G => weightedKernelConvolution (κ w.1)
      (fun z => K (w.1, z)) (fun y => f (w.1, y)) w.2
    Integrable H (τ.prod ν) ∧ (∫ w, ‖H w‖ ∂τ.prod ν) ≤ B * ∫ w, ‖f w‖ ∂(τ ⊗ₘ κ) := by
  let H := fun w : α × G => weightedKernelConvolution (κ w.1)
    (fun z => K (w.1, z)) (fun y => f (w.1, y)) w.2
  have hHm : Measurable H := weightedKernelConvolution_variable_measurable κ hKm hfm
  obtain ⟨hfs, hfi⟩ := (Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf
  have hs : ∀ᵐ t ∂τ, Integrable (fun z => H (t, z)) ν ∧
      (∫ z, ‖H (t, z)‖ ∂ν) ≤ B * ∫ y, ‖f (t, y)‖ ∂κ t := by
    filter_upwards [hfs, hki] with t ht hk
    have hh := weightedKernelConvolution_integrable_norm_le hk.1 ht
    exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_right hk.2 (integral_nonneg (fun _ => norm_nonneg _)))⟩
  have hti : Integrable (fun t => ∫ z, ‖H (t, z)‖ ∂ν) τ :=
    (hfi.const_mul B).mono' hHm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (hs.mono (fun t ht => by rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]; exact ht.2))
  have hi : Integrable H (τ.prod ν) :=
    (integrable_prod_iff hHm.aestronglyMeasurable).mpr ⟨hs.mono (fun _ h => h.1), hti⟩
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi.norm, Measure.integral_compProd hf.norm, ← integral_const_mul]
  exact integral_mono_ae hti (hfi.const_mul B) (hs.mono (fun _ h => h.2))

end
end DufetelleMath.MeasureTheory
