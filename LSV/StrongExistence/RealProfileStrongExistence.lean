/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.RealFactorPathwiseLocal
import LSV.StrongExistence.RealWeakPricePrefactor
import LSV.StrongExistence.SelectedPriceSobolevComparison
import LSV.StrongExistence.SelectedLogRealization
import LSV.MainTheorems.CalibratedWeakExistence

/-! The real profile of Proposition 15.5 for the selected weak law. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}
  {H : WholeSpaceGeneratorFluxes C}

/-- The selected real-factor weak law has a strong realization of
the same entire canonical path law and its original coefficient. -/
theorem WholeSpaceDensityCurve.OriginalSDEPathLaw.has_strong_realization_with_log
    (S : C.OriginalSDEPathLaw H)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (hEll : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun z : ℝ × ℝ => d.ell (t,z)))
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (hρ : ∀ K : Set (ℝ × ℝ), IsCompact K →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 d.T, ∀ x y z, (x,z) ∈ K → (y,z) ∈ K →
        |d.rho (t,(x,z)) - d.rho (t,(y,z))| ≤ L*|x-y|) :
    ∃ Q : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le (C.factorFirstCoefficients H),
      Q.pathLaw = S.covarianceLaw.pathLaw ∧ Q.HasStrongRealization (hT := hT) ∧
        Q.HasPathwiseUniquenessIn (hT := hT) univ ∧
        Q.HasStrongLogRealization (hT := hT) (d.wholeSpaceConditionalMoment C.density)
          d.b d.eta (fun w => Real.exp (d.ell w)) d.rho ∧
        d.FactorFirstLogPathwiseUniqueAtPriceCurve hT.le (d.wholeSpaceConditionalMoment C.density)
          d.b d.eta (fun w => Real.exp (d.ell w)) d.rho univ
          (fun t => Q.pathLaw.map (fun w => (w (scalarTimeClamp d.T hT.le t)).1)) := by
  obtain ⟨Q,hQ,hLog⟩ := S.exists_specified_factor_first_log
  let M := fun w => (Real.sqrt (d.wholeSpaceConditionalMoment C.density w))⁻¹
  have hM : Measurable M := H.core.conditional_measurable.sqrt.inv
  have hSob := C.price_inverse_root_local_sobolev H.core hlampos hi₀ h D DD K hK hD hDD hb hsec hc
    2 (by norm_num)
  have hq := C.priceMarginalDensity_measurable
  have hMarg : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      (Q.pathLaw : Measure (VectorPath d.T)).map (fun w : VectorPath d.T =>
        (w (scalarTimeClamp d.T hT.le t)).1) =
          volume.withDensity (fun x => C.priceMarginalDensity (t,x)) := by
    filter_upwards [C.priceMarginalDensity_represents_price,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht ht'
    let s := scalarTimeClamp d.T hT.le t
    have hs : s.val = t := scalarTimeClamp_value d.T hT.le t (Ioc_subset_Icc_self ht')
    have hl : (S.covarianceLaw.pathLaw : Measure (VectorPath d.T)).map (fun w : VectorPath d.T => w s) =
        (C.law t : Measure (ℝ × ℝ)) := by
      have hh := congrArg (fun m : ProbabilityMeasure (ℝ × ℝ) => (m : Measure (ℝ × ℝ)))
        (S.covarianceLaw.marginals s)
      rw [hs] at hh
      exact hh
    rw [hQ]
    change (S.covarianceLaw.pathLaw : Measure (VectorPath d.T)).map
      (Prod.fst ∘ (fun w : VectorPath d.T => w s)) = _
    rw [← Measure.map_map measurable_fst (ContinuousMap.measurable_eval s),hl]
    exact ht
  obtain ⟨La,_,haLip⟩ := original_scalar_spatial_lipschitz d.T d.amin d.amax K d.amin_pos
    d.amin_le_amax hK d.a D DD d.a_measurable hD hDD d.a_bounds hb hsec hc
  have ha : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      ∀ x y, |d.a (t,x)-d.a (t,y)| ≤ (La : ℝ)*|x-y| :=
    haLip.mono (fun _ ht x y => by simpa only [Real.dist_eq] using ht.1.dist_le_mul x y)
  have hFactor : d.ScalarFactorPathwiseUniqueIn hT.le (C.factorFirstCoefficients H) univ :=
    d.real_factor_pathwiseUnique hT h (C.factorFirstCoefficients H) rfl rfl
  have hCoef := C.real_price_prefactor_local_bounds h hEll La La.coe_nonneg ha hρ
  have hUnique : Q.HasPathwiseUniquenessIn (hT := hT) univ := by
    exact Q.has_pathwise_uniqueness_in_of_density (hT := hT) univ isOpen_univ hFactor
      M hM C.realPricePrefactor (C.factor_first_price_split H) C.priceMarginalDensity hq hMarg
      (show (1 : ℝ) < 2*2/(1+2) by norm_num) hCoef hSob
  have hStrong : Q.HasStrongRealization (hT := hT) := by
    intro Ω _ ν _ 𝒢 Z hZ hZ₀ hZw hZw₀ hZind hZinit hZincr hB hU
    exact Q.realization_on_open_factor (hT := hT) univ isOpen_univ
      hFactor
      (ae_of_all _ (fun _ _ => mem_univ _))
      M hM C.realPricePrefactor (C.factor_first_price_split H) C.priceMarginalDensity hq hMarg
      (show (1 : ℝ) < 2*2/(1+2) by norm_num) hCoef hSob
      ν 𝒢 Z hZ hZ₀ hZw hZw₀ hZind hZinit hZincr hB hU
  let v := fun w => Real.exp (d.ell w)
  let N := d.wholeSpaceConditionalMoment C.density
  have hv : Measurable v := d.ell_measurable.exp
  refine ⟨Q,hQ,hStrong,hUnique,
    Q.has_strong_log_realization (hT := hT) N d.b d.eta v d.rho H.core.conditional_measurable
      d.eta_measurable hv d.rho_measurable hStrong hLog,?_⟩
  apply Q.log_pathwise_unique_at_price_curve (hT := hT) univ N d.b d.eta v d.rho
    H.core.conditional_measurable d.b_measurable d.eta_measurable hv d.rho_measurable
  · intro t ht x y _
    exact (d.rho_bound t ht x y).trans d.rhoStar_lt_one.le
  · intro t ht x y _
    have hVol : calibratedLogPriceVolatility d.a N v (t,(x,y)) =
        Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t,(x,y))) :=
      calibratedLogPriceVolatility_formula d.a N v _ (d.amin_pos.le.trans (d.a_bounds _ ht _).1)
        (Real.exp_pos _).le
    rw [hVol]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · exact hUnique

/-- Exponential-price specialization of the selected real weak law. -/
theorem WholeSpaceDensityCurve.OriginalSDEPathLaw.has_strong_realization
    (S : C.OriginalSDEPathLaw H)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (hEll : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun z : ℝ × ℝ => d.ell (t,z)))
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (hρ : ∀ K : Set (ℝ × ℝ), IsCompact K →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 d.T, ∀ x y z, (x,z) ∈ K → (y,z) ∈ K →
        |d.rho (t,(x,z)) - d.rho (t,(y,z))| ≤ L*|x-y|) :
    ∃ Q : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le (C.factorFirstCoefficients H),
      Q.pathLaw = S.covarianceLaw.pathLaw ∧ Q.HasStrongRealization (hT := hT) ∧
        Q.HasPathwiseUniquenessIn (hT := hT) univ := by
  obtain ⟨Q,hQ,hS,hU,_,_⟩ := S.has_strong_realization_with_log hlampos hi₀ h hEll
    D DD K hK hD hDD hb hsec hc hρ
  exact ⟨Q,hQ,hS,hU⟩

/-- Real part of Proposition 15.5. The local Lipschitz sections in
(H4) give sectional continuity, and the slope bounds use the
original weak derivatives. -/
theorem real_factor_calibrated_strong_realization
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 < lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (hp₀ : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (hEll : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), LocallyLipschitz (fun z : ℝ × ℝ => d.ell (t,z)))
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (hρ : ∀ K : Set (ℝ × ℝ), IsCompact K →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 d.T, ∀ x y z, (x,z) ∈ K → (y,z) ∈ K →
        |d.rho (t,(x,z)) - d.rho (t,(y,z))| ≤ L*|x-y|) :
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      ∃ H : WholeSpaceGeneratorFluxes C, ∃ S : C.OriginalSDEPathLaw H,
        C.CalibratedSDEConclusions H S ∧ S.HasPositiveLogPriceDensity ∧
          ∃ Q : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le (C.factorFirstCoefficients H),
            Q.pathLaw = S.covarianceLaw.pathLaw ∧ Q.HasStrongRealization (hT := hT) ∧
        Q.HasPathwiseUniquenessIn (hT := hT) univ := by
  obtain ⟨C,H,S,hS,hp⟩ := d.calibrated_weak_existence hT lam hlam μ₀ hi₀ hp₀
    h K hK D DD hD hDD hb hsec hc
  exact ⟨C,H,S,hS,hp,S.has_strong_realization hlam hi₀ h (hEll.mono (fun _ ht => ht.continuous))
    D DD K hK hD hDD hb hsec hc hρ⟩

/-- Proposition 15.5 for the real profile, in the logarithmic equation (15.6). -/
theorem real_factor_calibrated_strong_log_realization
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 < lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (hp₀ : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (hEll : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), LocallyLipschitz (fun z : ℝ × ℝ => d.ell (t,z)))
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (hρ : ∀ K : Set (ℝ × ℝ), IsCompact K →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 d.T, ∀ x y z, (x,z) ∈ K → (y,z) ∈ K →
        |d.rho (t,(x,z)) - d.rho (t,(y,z))| ≤ L*|x-y|) :
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      ∃ H : WholeSpaceGeneratorFluxes C, ∃ S : C.OriginalSDEPathLaw H,
        C.CalibratedSDEConclusions H S ∧ S.HasPositiveLogPriceDensity ∧
          ∃ Q : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le (C.factorFirstCoefficients H),
            Q.pathLaw = S.covarianceLaw.pathLaw ∧ Q.HasStrongRealization (hT := hT) ∧
        Q.HasPathwiseUniquenessIn (hT := hT) univ ∧
        Q.HasStrongLogRealization (hT := hT) (d.wholeSpaceConditionalMoment C.density)
          d.b d.eta (fun w => Real.exp (d.ell w)) d.rho ∧
        d.FactorFirstLogPathwiseUniqueAtPriceCurve hT.le (d.wholeSpaceConditionalMoment C.density)
          d.b d.eta (fun w => Real.exp (d.ell w)) d.rho univ
          (fun t => Q.pathLaw.map (fun w => (w (scalarTimeClamp d.T hT.le t)).1)) := by
  obtain ⟨C,H,S,hS,hp⟩ := d.calibrated_weak_existence hT lam hlam μ₀ hi₀ hp₀
    h K hK D DD hD hDD hb hsec hc
  exact ⟨C,H,S,hS,hp,S.has_strong_realization_with_log hlam hi₀ h (hEll.mono (fun _ ht => ht.continuous))
    D DD K hK hD hDD hb hsec hc hρ⟩

/-- Constant-correlation exp–OU as an instance of the real profile. The
normalized log variance may have an arbitrary deterministic intercept. -/
theorem exp_ou_calibrated_strong_realization
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 < lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (hp₀ : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x)))
    (κ θ σ γ ρ : ℝ) (g : ℝ → ℝ)
    (_hDrift : ∀ t ∈ Icc 0 d.T, ∀ y, d.b (t,y) = κ*(θ-y))
    (_hDiffusion : ∀ t ∈ Icc 0 d.T, ∀ y, d.eta (t,y) = σ)
    (hVariance : ∀ t ∈ Icc 0 d.T, ∀ x y, d.ell (t,(x,y)) = g t+γ*y)
    (hCorrelation : ∀ t ∈ Icc 0 d.T, ∀ x y, d.rho (t,(x,y)) = ρ) :
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      ∃ H : WholeSpaceGeneratorFluxes C, ∃ S : C.OriginalSDEPathLaw H,
        C.CalibratedSDEConclusions H S ∧ S.HasPositiveLogPriceDensity ∧
          ∃ Q : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le (C.factorFirstCoefficients H),
            Q.pathLaw = S.covarianceLaw.pathLaw ∧ Q.HasStrongRealization (hT := hT) ∧
        Q.HasPathwiseUniquenessIn (hT := hT) univ := by
  have hEll : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      LocallyLipschitz (fun z : ℝ × ℝ => d.ell (t,z)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
    have he : (fun z : ℝ × ℝ => d.ell (t,z)) = fun z => g t+γ*z.2 :=
      funext (fun z => hVariance t ht z.1 z.2)
    rw [he]
    have hh : LipschitzWith ⟨|γ|,abs_nonneg _⟩ (fun z : ℝ × ℝ => g t+γ*z.2) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      change dist (g t+γ*x.2) (g t+γ*y.2) ≤ |γ| * dist x y
      rw [Real.dist_eq,show g t+γ*x.2-(g t+γ*y.2) = γ*(x.2-y.2) by ring,abs_mul,Prod.dist_eq]
      exact mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact le_max_right _ _) (abs_nonneg _)
    exact hh.locallyLipschitz
  exact d.real_factor_calibrated_strong_realization hT lam hlam μ₀ hi₀ hp₀ h hEll
    K hK D DD hD hDD hb hsec hc (fun _ _ =>
      ⟨0,le_rfl,fun t ht x y z _ _ => by rw [hCorrelation t ht x z,hCorrelation t ht y z]; simp⟩)

end LSV.OriginalLSVCoefficientValues
