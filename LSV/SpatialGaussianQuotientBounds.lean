import LSV.SpatialGaussianLawC1
import LSV.SpatialGaussianCompactLower
import DufetelleMath.Analysis.QuotientDerivativeBounds

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

theorem spatial_quotient_fderiv_bound (f g : ℝ×ℝ→ℝ) (z : ℝ×ℝ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (c U V W : ℝ) (hc : 0<c) (hgc : c≤g z)
    (hU : ‖f z‖≤U) (hV : ‖fderiv ℝ f z‖≤V) (hW : ‖fderiv ℝ g z‖≤W) :
    ‖fderiv ℝ (fun x=>f x/g x) z‖≤U/c^2*W+V/c := by
  exact DufetelleMath.Analysis.norm_fderiv_div_le hf hg hc
    (hgc.trans (Real.le_norm_self _)) hU hV hW

/-- Values and true derivatives of the averaged coefficient are bounded
locally by its original L¹ norm. The lower density bound is an explicit
input here and is constructed uniformly from tightness by the next layer. -/
theorem spatialGaussianConditionalWeight_C1_bound
    (lo hi : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀ (μ : ProbabilityMeasure (ℝ×ℝ)) (A : ℝ),A∈Icc lo hi→
      ∀ f : ℝ×ℝ→ℝ,Measurable f→Integrable f (μ : Measure (ℝ×ℝ))→
      ∀c : ℝ,0<c→∀z,c≤spatialGaussianLawDensity μ A z→
      ‖spatialGaussianConditionalWeight μ A f z‖≤(B/c)*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ))) ∧
      ‖fderiv ℝ (spatialGaussianConditionalWeight μ A f) z‖≤
        (B^2/c^2+B/c)*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ))) := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianLawWeight_uniform_C1_bound lo hi hlo
  refine ⟨B,hB,?_⟩
  intro μ A hA f hfm hfi c hc z hz
  have hAp:=hlo.trans_le hA.1
  have hN:=hb μ A hA f hfm hfi z
  have hD:=hb μ A hA (fun _=>1) measurable_const (integrable_const 1) z
  simp only [norm_one,integral_const,probReal_univ,smul_eq_mul,mul_one] at hD
  constructor
  · change ‖spatialGaussianLawWeight μ A f z/spatialGaussianLawDensity μ A z‖≤_
    rw [norm_div,Real.norm_of_nonneg (spatialGaussianLawDensity_positive μ A hAp z).le]
    calc
      _≤(B*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ))))/c:=by
        exact (div_le_div_of_nonneg_right hN.1 (spatialGaussianLawDensity_positive μ A hAp z).le).trans
          (div_le_div_of_nonneg_left ((norm_nonneg _).trans hN.1) hc hz)
      _=_:=by ring
  · have hh:=spatial_quotient_fderiv_bound
      (spatialGaussianLawWeight μ A f) (spatialGaussianLawDensity μ A) z
      ((spatialGaussianLawWeight_contDiff_one μ A hAp f hfm hfi).differentiable (by norm_num)).differentiableAt
      ((spatialGaussianLawDensity_contDiff_one μ A hAp).differentiable (by norm_num)).differentiableAt
      c (B*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ)))) (B*(∫y,‖f y‖ ∂(μ : Measure (ℝ×ℝ)))) B
      hc hz hN.1 hN.2 hD.2
    exact hh.trans_eq (by ring)

end
end LSV
