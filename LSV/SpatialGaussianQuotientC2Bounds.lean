import LSV.SpatialGaussianLawC2
import LSV.SpatialGaussianQuotientBounds
import DufetelleMath.Analysis.QuotientDerivativeBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

theorem spatial_fderiv_mul_norm_le (f g : ℝ × ℝ → ℝ) (z : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ‖fderiv ℝ (fun x => f x * g x) z‖ ≤
      ‖f z‖ * ‖fderiv ℝ g z‖ + ‖g z‖ * ‖fderiv ℝ f z‖ :=
  DufetelleMath.Analysis.norm_fderiv_mul_le hf hg

/-- A first directional derivative of the quotient, as an equality of
the actual derivative fields on the whole plane. -/
theorem spatial_directional_quotient_eq (f g : ℝ × ℝ → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hgn : ∀z, g z ≠ 0)
    (u : ℝ × ℝ) :
    (fun z => fderiv ℝ (fun x => f x / g x) z u) =
      (fun z => (fderiv ℝ f z u * g z - f z * fderiv ℝ g z u) / (g z * g z)) := by
  funext z
  exact DufetelleMath.Analysis.fderiv_div_apply_eq (hf z) (hg z) (hgn z) u

set_option linter.unusedVariables false in
/-- The derivative of a directional derivative of a quotient is bounded
using only real derivatives of the numerator and denominator. The bound
is linear in the numerator budget M, with no square of that budget. -/
theorem spatial_quotient_directional_fderiv_bound (f g : ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hgn : ∀z, g z ≠ 0)
    (z u : ℝ × ℝ) (c B M : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hgc : c ≤ g z)
    (hf0 : ‖f z‖ ≤ B*M) (hg0 : ‖g z‖ ≤ B)
    (hf1 : ‖fderiv ℝ f z‖ ≤ B*M) (hg1 : ‖fderiv ℝ g z‖ ≤ B)
    (hfu0 : ‖fderiv ℝ f z u‖ ≤ B*M) (hgu0 : ‖fderiv ℝ g z u‖ ≤ B)
    (hfu1 : ‖fderiv ℝ (fun x => fderiv ℝ f x u) z‖ ≤ B*M)
    (hgu1 : ‖fderiv ℝ (fun x => fderiv ℝ g x u) z‖ ≤ B) :
    ‖fderiv ℝ (fun x => fderiv ℝ (fun y => f y / g y) x u) z‖ ≤
      (4*B^4/c^4 + 4*B^2/c^2)*M := by
  exact DufetelleMath.Analysis.norm_fderiv_directional_div_le
    hf.contDiffAt hg.contDiffAt u c B M hc hB hM (hgc.trans (Real.le_norm_self _))
    hf0 hg0 hf1 hg1 hfu0 hgu0 hfu1 hgu1

/-- Uniform local C2 budgets for the actual Gaussian conditional average.
Both Hessian rows are controlled, and the original weight appears only
through its L1 norm. The lower density bound is supplied by compactness. -/
theorem spatialGaussianConditionalWeight_uniform_C2_bound
    (lo hi : ℝ) (hlo : 0 < lo) (c : ℝ) (hc : 0 < c) :
    ∃B : ℝ, 0 ≤ B ∧ ∀(μ : ProbabilityMeasure (ℝ × ℝ)) (A : ℝ), A ∈ Icc lo hi →
      ∀f : ℝ × ℝ → ℝ, Measurable f → Integrable f (μ : Measure (ℝ × ℝ)) →
      ∀z, c ≤ spatialGaussianLawDensity μ A z →
        ‖spatialGaussianConditionalWeight μ A f z‖ ≤ B*(∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) ∧
        ‖fderiv ℝ (spatialGaussianConditionalWeight μ A f) z‖ ≤ B*(∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) ∧
        ‖fderiv ℝ (partialX (spatialGaussianConditionalWeight μ A f)) z‖ ≤ B*(∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) ∧
        ‖fderiv ℝ (partialY (spatialGaussianConditionalWeight μ A f)) z‖ ≤ B*(∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) := by
  obtain ⟨B, hB, hb⟩ := spatialGaussianLawWeight_jet_uniform_C1_bound lo hi hlo
  let U0 := B/c
  let U1 := B^2/c^2+B/c
  let U2 := 4*B^4/c^4+4*B^2/c^2
  have hu0 : 0 ≤ U0 := by dsimp [U0]; positivity
  have hu1 : 0 ≤ U1 := by dsimp [U1]; positivity
  have hu2 : 0 ≤ U2 := by dsimp [U2]; positivity
  refine ⟨U0+U1+U2, by positivity, ?_⟩
  intro μ A hA f hfm hfi z hz
  have hAp := hlo.trans_le hA.1
  let M := ∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hN := hb μ A hA f hfm hfi
  have hD := hb μ A hA (fun _ => 1) measurable_const (integrable_const 1)
  simp only [norm_one, integral_const, probReal_univ, one_smul, mul_one] at hD
  have hnf := spatialGaussianLawWeight_contDiff_two μ A hAp f hfm hfi
  have hdf := spatialGaussianLawDensity_contDiff_two μ A hAp
  have hdn := fun y => (spatialGaussianLawDensity_positive μ A hAp y).ne'
  have h0 : ‖spatialGaussianConditionalWeight μ A f z‖ ≤ U0*M := by
    change ‖spatialGaussianLawWeight μ A f z / spatialGaussianLawDensity μ A z‖ ≤ _
    rw [norm_div, Real.norm_of_nonneg (spatialGaussianLawDensity_positive μ A hAp z).le]
    calc
      _ ≤ (B*M)/c := (div_le_div_of_nonneg_right (hN 0 z).1
        (spatialGaussianLawDensity_positive μ A hAp z).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hB hM) hc hz)
      _ = _ := by dsimp [U0]; ring
  have h1 : ‖fderiv ℝ (spatialGaussianConditionalWeight μ A f) z‖ ≤ U1*M := by
    have hh := spatial_quotient_fderiv_bound
      (spatialGaussianLawWeight μ A f) (spatialGaussianLawDensity μ A) z
      (hnf.differentiable (by norm_num) z) (hdf.differentiable (by norm_num) z)
      c (B*M) (B*M) B hc hz (hN 0 z).1 (hN 0 z).2 (hD 0 z).2
    exact hh.trans_eq (by dsimp [U1]; ring)
  have h2 : ‖fderiv ℝ (partialX (spatialGaussianConditionalWeight μ A f)) z‖ ≤ U2*M :=
    spatial_quotient_directional_fderiv_bound _ _ hnf hdf hdn z (1,0) c B M hc hB hM hz
      (hN 0 z).1 (hD 0 z).1 (hN 0 z).2 (hD 0 z).2
      (hN 1 z).1 (hD 1 z).1 (hN 1 z).2 (hD 1 z).2
  have h3 : ‖fderiv ℝ (partialY (spatialGaussianConditionalWeight μ A f)) z‖ ≤ U2*M :=
    spatial_quotient_directional_fderiv_bound _ _ hnf hdf hdn z (0,1) c B M hc hB hM hz
      (hN 0 z).1 (hD 0 z).1 (hN 0 z).2 (hD 0 z).2
      (hN 2 z).1 (hD 2 z).1 (hN 2 z).2 (hD 2 z).2
  exact ⟨h0.trans (mul_le_mul_of_nonneg_right (by linarith) hM),
    h1.trans (mul_le_mul_of_nonneg_right (by linarith) hM),
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) hM),
    h3.trans (mul_le_mul_of_nonneg_right (by linarith) hM)⟩

end
end LSV
