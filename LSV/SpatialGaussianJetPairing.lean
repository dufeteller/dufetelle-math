import LSV.SpatialGaussianLawJets
import LSV.ScalarScoreTimeDerivative
import DufetelleMath.Analysis.DirectionalIntegrationByParts
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

set_option linter.unusedVariables false in
/-- Compact-test integration by parts for a genuine C1 and L1 field. -/
theorem spatialC1_directional_pairing (p : ℝ×ℝ→ℝ) (hp : ContDiff ℝ 1 p)
    (hi : Integrable p volume) (v : ℝ×ℝ)
    (hdi : Integrable (fun z=>fderiv ℝ p z v) volume)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫z,φ z*fderiv ℝ p z v)= -(∫z,fderiv ℝ φ z v*p z) :=
  DufetelleMath.Analysis.integral_mul_fderiv_eq_neg_fderiv_mul_of_compactSupport
    hp (hφ.of_le (by simp)) hc v

def spatialJetAdjointSign : Fin 6→ℝ := ![1,-1,-1,1,1,1]

/-- Twice applying genuine integration by parts identifies every adjoint
jet, including the mixed derivative. -/
theorem spatialC1Jets_pairing (p : ℝ×ℝ→ℝ)
    (hp : ∀i : Fin 6,ContDiff ℝ 1 (spatialTestJet p i))
    (hi : ∀i : Fin 6,Integrable (spatialTestJet p i) volume)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 6) :
    (∫z,φ z*spatialTestJet p i z)=
      spatialJetAdjointSign i*(∫z,spatialTestJet φ i z*p z) := by
  have hx : (∫z,φ z*partialX p z)= -(∫z,partialX φ z*p z):=
    spatialC1_directional_pairing p (hp 0) (hi 0) (1,0) (hi 1) φ hφ hc
  have hy : (∫z,φ z*partialY p z)= -(∫z,partialY φ z*p z):=
    spatialC1_directional_pairing p (hp 0) (hi 0) (0,1) (hi 2) φ hφ hc
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have pair := DufetelleMath.Analysis.integral_mul_fderiv_fderiv_eq_of_compactSupport
    (μ := (volume : Measure (ℝ × ℝ))) (p := p) (φ := φ)
  fin_cases i
  · simp [spatialTestJet,spatialJetAdjointSign]
  · simpa [spatialTestJet,spatialJetAdjointSign] using hx
  · simpa [spatialTestJet,spatialJetAdjointSign] using hy
  · change (∫z,φ z*partialX (partialX p) z)=1*(∫z,partialX (partialX φ) z*p z)
    rw [one_mul]
    exact pair (1, 0) (1, 0) (hp 0) (hp 1) hφ₂ hc
  · change (∫z,φ z*partialY (partialX p) z)=1*(∫z,partialY (partialX φ) z*p z)
    have h := pair (1, 0) (0, 1) (hp 0) (hp 1) hφ₂ hc
    change (∫z,φ z*partialY (partialX p) z) = (∫z,partialX (partialY φ) z*p z) at h
    simpa only [one_mul, smooth_mixed_partials_commute φ hφ] using h
  · change (∫z,φ z*partialY (partialY p) z)=1*(∫z,partialY (partialY φ) z*p z)
    rw [one_mul]
    exact pair (0, 1) (0, 1) (hp 0) (hp 2) hφ₂ hc

/-- All the Gaussian flux jets used above are genuinely C1. -/
theorem spatialGaussianLawWeight_jet_contDiff_one (μ : ProbabilityMeasure (ℝ×ℝ))
    (A : ℝ) (hA : 0<A) (f : ℝ×ℝ→ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ×ℝ))) (i : Fin 6) :
    ContDiff ℝ 1 (spatialTestJet (spatialGaussianLawWeight μ A f) i) := by
  rw [spatialGaussianLawWeight_jet μ A hA f hfm hfi i]
  obtain ⟨B,hB,hb⟩:=spatialGaussianTensor_uniform_C1_bound A A hA
  exact spatialWeightedConvolution_contDiff_one _ _ f
    ((spatialGaussianTensor_contDiff A _ _).of_le (by simp)) hfm hfi B B
    (fun z=>(hb A ⟨le_rfl,le_rfl⟩ _ _ z).1)
    (fun z=>(hb A ⟨le_rfl,le_rfl⟩ _ _ z).2)

theorem spatialGaussianLawWeight_jet_pairing (μ : ProbabilityMeasure (ℝ×ℝ))
    (A : ℝ) (hA : 0<A) (f : ℝ×ℝ→ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ×ℝ)))
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 6) :
    (∫z,φ z*spatialWeightedConvolution (μ : Measure (ℝ×ℝ)) (spatialGaussianJet A i) f z)=
      spatialJetAdjointSign i*(∫z,spatialTestJet φ i z*spatialGaussianLawWeight μ A f z) := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianLawWeight_jet_uniform_L1 A hA
  rw [←spatialGaussianLawWeight_jet μ A hA f hfm hfi i]
  exact spatialC1Jets_pairing _
    (spatialGaussianLawWeight_jet_contDiff_one μ A hA f hfm hfi)
    (fun i=>(hb μ A le_rfl f hfm hfi i).1) φ hφ hc i

end
end LSV
