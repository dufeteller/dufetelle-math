/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.UniformMoments
import LSV.PositiveFactor.Scaffold.PowerEvolution
import LSV.PositiveFactor.Scaffold.FixedCurveMoments
import LSV.Classical.WholeSpaceCoefficientOccupation

/-! Generic fixed-index tools for the positive-factor branch. Adapted from the
existing Heston proofs; no modifications to their declarations. -/
open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ContDiff Polynomial BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

/-- Gronwall on actual curves, from a uniform pointwise generator bound.
The fixed-index drift envelope is only used to justify cutoff removal. -/
theorem family_positive_moment
    (T : ℝ) (hTbook : 0 < T) (coeff : ℕ → OriginalLSVCoefficientValues)
    (horizon : ∀ n, (coeff n).T = T) (hT : ∀ n, 0 < (coeff n).T)
    (lam : ℝ) (hlampos : 0 < lam)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (initial : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (initial_eq : ∀ n, clippedInitialLaw μ n = initial n)
    (curves : ∀ n, (coeff n).WholeSpaceDensityCurve (hT n) lam hlampos.le (initial n))
    (fluxes : ∀ n, OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes (curves n))
    (hGaussian : ∀ n, Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2^2))
      (initial n : Measure (ℝ × ℝ)))
    (K₀ K₁ : ℕ → ℝ) (hK₀ : ∀ n, 0 ≤ K₀ n) (hK₁ : ∀ n, 0 ≤ K₁ n)
    (hDrift : ∀ n t, t ∈ Icc 0 (coeff n).T → ∀ z : ℝ,
      |(coeff n).b (t,z)| ≤ K₀ n + K₁ n * Real.exp (-z))
    (m C : ℝ) (hC : 0 ≤ C)
    (hSource : ∀ n t, t ∈ Icc 0 (coeff n).T → ∀ z : ℝ,
      ((coeff n).b (t,z)*m+(coeff n).eta (t,z)^2/2*m^2)*Real.exp (m*z) ≤
        C*(1+Real.exp (m*z)))
    (hi : Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      Integrable (fun z : ℝ × ℝ => Real.exp (m*z.2)) ((curves n).law t : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (m*z.2) ∂((curves n).law t : Measure (ℝ × ℝ))) ≤ B := by
  let m₀ := 1 + ∫ z : ℝ × ℝ, z.2 ^ m ∂(μ : Measure (ℝ × ℝ))
  have hm₀ : 0 ≤ m₀ := add_nonneg zero_le_one
    (integral_nonneg_of_ae (hpos.mono (fun _ hz => Real.rpow_nonneg hz.le _)))
  let B := (1+m₀) * Real.exp (C*T)
  refine ⟨B, mul_nonneg (add_nonneg zero_le_one hm₀) (Real.exp_pos _).le, ?_⟩
  intro n
  let Q := curves n
  let d := coeff n
  let K := narrowContinuousKernel Q.law Q.continuous
  let I := initial_log_approximation μ hpos
  let E := fun z : ℝ × ℝ => Real.exp (m * z.2)
  let M := fun t => ∫ z, E z ∂(Q.law t : Measure (ℝ × ℝ))
  have hE : Measurable E := by dsimp [E]; fun_prop
  have hM : Measurable M :=
    ((hE.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have h0 := I.moments m hi n
  rw [I.actual n, initial_eq n] at h0
  obtain ⟨Bₙ,hBₙ,hLn⟩ := curve_factor_exponential_moment Q hlampos (hGaussian n) m
  have hLn' (t : ℝ) (ht : t ∈ Icc 0 T) := hLn t (by simpa only [horizon n] using ht)
  have hbd (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ M t ∧ M t ≤ Bₙ :=
    ⟨integral_nonneg (fun z => (Real.exp_pos _).le), (hLn' t ht).2⟩
  have hGr (t : ℝ) (ht : t ∈ Icc 0 T) : M t ≤ m₀ + C * (∫ s in Ioc 0 t, 1 + M s) := by
    let τ := volume.restrict (Ioc 0 t)
    let Ω := τ ⊗ₘ K
    let L := fun w : ℝ × (ℝ × ℝ) =>
      (d.b (w.1,w.2.2) * m + d.eta (w.1,w.2.2) ^ 2 / 2 * m ^ 2) * E w.2
    have ht' : t ∈ Icc 0 d.T := by simpa only [d,horizon n] using ht
    have hτ : τ ≤ compactTimeMeasure d.T := by
      apply Measure.restrict_mono _ le_rfl
      intro s hs
      exact ⟨hs.1.le, hs.2.trans ht'.2⟩
    have hΩ : Ω ≤ compactTimeMeasure d.T ⊗ₘ K := by
      apply Measure.le_iff.mpr
      intro s hs
      rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
      exact lintegral_mono' hτ le_rfl
    obtain ⟨hLi, heq⟩ := curve_log_power_evolution Q (fluxes n) hlampos (hGaussian n)
      (K₀ n) (K₁ n) (hK₀ n) (hK₁ n) (hDrift n) m t ht'
    have hLi' : Integrable L Ω := hLi
    have he : M t = (∫ z, E z ∂(initial n : Measure (ℝ × ℝ))) +
        ∫ w, L w ∂Ω := by
      rw [Measure.integral_compProd hLi']
      rw [intervalIntegral.integral_of_le ht.1] at heq
      exact heq
    have hEi : Integrable (fun w : ℝ × (ℝ × ℝ) => E w.2) Ω :=
      (curve_factor_exponential_occupation Q hlampos (hGaussian n) m).mono_measure hΩ
    have hR : Integrable (fun w : ℝ × (ℝ × ℝ) => C * (1 + E w.2)) Ω :=
      ((integrable_const (1 : ℝ)).add hEi).const_mul C
    have hmem : ∀ᵐ w ∂Ω, w.1 ∈ Icc 0 d.T := by
      apply Measure.ae_compProd_of_ae_fst _ measurableSet_Icc
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      exact ⟨hs.1.le,hs.2.trans ht'.2⟩
    have hLg : (∫ w, L w ∂Ω) ≤ ∫ w : ℝ × (ℝ × ℝ), C * (1 + E w.2) ∂Ω :=
      integral_mono_ae hLi' hR (hmem.mono (fun w hw => hSource n w.1 hw w.2.2))
    have hRval :
        (∫ w : ℝ × (ℝ × ℝ), C * (1 + E w.2) ∂Ω) =
        C * (∫ s in Ioc 0 t, 1 + M s) := by
      rw [Measure.integral_compProd hR, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      change (∫ z, C * (1 + E z) ∂(Q.law s : Measure (ℝ × ℝ))) = C * (1 + M s)
      rw [integral_const_mul, integral_add (integrable_const _) (hLn' s ⟨hs.1.le, hs.2.trans ht.2⟩).1]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, M]
      rfl
    rw [hRval] at hLg
    rw [he]
    exact add_le_add h0.2 hLg
  intro t ht
  exact ⟨(hLn' t ht).1,
    positive_moment_gronwall M T C Bₙ m₀ hTbook hC hBₙ hm₀ hM hbd hGr t ht⟩


end
end LSV.PositiveFactor.Scaffold
