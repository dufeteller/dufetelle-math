import LSV.StrongExistence.PositiveFactorPathwiseLocal
import LSV.StrongExistence.PositiveWeakPricePrefactor
import LSV.StrongExistence.SelectedPriceSobolevComparison
import LSV.StrongExistence.StrongRealizationConclusion
import LSV.MainTheorems.PositiveFactorCalibratedWeakExistence

/-! The positive profile of Proposition 15.5 for the selected weak law. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV.PositiveFactor

open Scaffold LSV.Heston LSV.HestonPreparation

variable {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {I : PositiveInitialData P μ}

/-- Strong realization of the same selected positive-factor path law.
The sole additional coefficient premise is the local spatial Lipschitz
condition on correlation in Proposition 15.5. -/
theorem PositiveFactorWeakSolution.has_strong_realization
    (S : PositiveFactorWeakSolution A P F μ I)
    (hρ : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ univ ×ˢ Ioi (0 : ℝ) →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 A.T, ∀ x y z, (x,z) ∈ K → (y,z) ∈ K →
        |F.rho (t,(x,z)) - F.rho (t,(y,z))| ≤ L * |x-y|) :
    ∃ H : (F.coefficients 0).SpecifiedCanonicalFactorFirstWeakLaw A.T_pos.le S.factorFirstCoefficients,
      H.pathLaw = S.common.physicalLaw ∧ H.HasStrongRealization (hT := A.T_pos) ∧
        H.HasPathwiseUniquenessIn (hT := A.T_pos) (Ioi 0) := by
  obtain ⟨H,hH⟩ := S.exists_specified_factor_first
  obtain ⟨p,q,hp,hq,hMarg,hSob⟩ := S.exists_normalized_price_inverse_root_local_sobolev
  let d := F.coefficients 0
  let M := fun w => (Real.sqrt (positiveModelMoment d S.common.density w))⁻¹
  have hM : Measurable M :=
    (positive_model_moment_measurable d S.common.density S.common.measurable).sqrt.inv
  have hPos : ∀ᵐ w ∂(H.pathLaw : Measure (VectorPath (F.coefficients 0).T)), ∀ t, (w t).2 ∈ Ioi (0 : ℝ) := by
    rw [hH]
    exact S.positive_paths
  have hMarg' : ∀ᵐ t ∂volume.restrict (Ioc 0 (F.coefficients 0).T),
      (H.pathLaw : Measure (VectorPath (F.coefficients 0).T)).map
        (fun w : VectorPath (F.coefficients 0).T =>
          (w (scalarTimeClamp (F.coefficients 0).T A.T_pos.le t)).1) =
            volume.withDensity (fun x => q (t,x)) := by
    rw [hH]
    change ∀ᵐ t ∂volume.restrict (Ioc 0 A.T),
      (S.common.physicalLaw : Measure (PositivePath A.T)).map
        (fun w : PositivePath A.T => (w (scalarTimeClamp A.T A.T_pos.le t)).1) =
          volume.withDensity (fun x => q (t,x))
    exact hMarg
  have hUnique : H.HasPathwiseUniquenessIn (hT := A.T_pos) (Ioi 0) := by
    exact H.has_pathwise_uniqueness_in_of_density (hT := A.T_pos) (Ioi 0) isOpen_Ioi
      S.positive_factor_pathwiseUnique M hM S.normalizedPricePrefactor S.factor_first_price_split
      q hq hMarg' hp (S.normalized_price_prefactor_local_bounds hρ) hSob
  refine ⟨H,hH,?_,hUnique⟩
  intro Ω _ ν _ 𝒢 Z hZ hZ₀ hZw hZw₀ hZind hZinit hZincr hB hU
  exact H.realization_on_open_factor (hT := A.T_pos) (Ioi 0) isOpen_Ioi
    S.positive_factor_pathwiseUnique hPos M hM S.normalizedPricePrefactor S.factor_first_price_split
    q hq hMarg' hp (S.normalized_price_prefactor_local_bounds hρ) hSob
    ν 𝒢 Z hZ hZ₀ hZw hZw₀ hZind hZinit hZincr hB hU

/-- Positive part of Proposition 15.5. The witness comes from the
existing positive weak existence theorem and retains its exact
density regularity range. -/
theorem positive_factor_calibrated_strong_realization_core
    (A : LocalVariance) (P : PositiveParameters) (F : PositiveInput A P)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (hρ : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ univ ×ˢ Ioi (0 : ℝ) →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 A.T, ∀ x y z, (x,z) ∈ K → (y,z) ∈ K →
        |F.rho (t,(x,z)) - F.rho (t,(y,z))| ≤ L * |x-y|) :
    ∃ S : PositiveFactorWeakSolution A P F μ I,
      PositiveSobolevRegularity A.T P.nu P.gstar S.pPhysical ∧
        ∃ H : (F.coefficients 0).SpecifiedCanonicalFactorFirstWeakLaw A.T_pos.le S.factorFirstCoefficients,
          H.pathLaw = S.common.physicalLaw ∧ H.HasStrongRealization (hT := A.T_pos) ∧
        H.HasPathwiseUniquenessIn (hT := A.T_pos) (Ioi 0) := by
  obtain ⟨S,hS⟩ := positive_factor_calibrated_weak_existence_core A P F μ I
  exact ⟨S,hS,S.has_strong_realization hρ⟩

/-- The positive profile with the original joint initial-law class. -/
theorem positive_factor_calibrated_strong_realization
    (A : LocalVariance) (P : PositiveParameters) (F : PositiveInput A P)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitial P μ)
    (hρ : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ univ ×ˢ Ioi (0 : ℝ) →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 A.T, ∀ x y z, (x,z) ∈ K → (y,z) ∈ K →
        |F.rho (t,(x,z)) - F.rho (t,(y,z))| ≤ L * |x-y|) :
    ∃ S : PositiveFactorWeakSolution A P F μ I.toData,
      PositiveSobolevRegularity A.T P.nu P.gstar S.pPhysical ∧
        ∃ H : (F.coefficients 0).SpecifiedCanonicalFactorFirstWeakLaw A.T_pos.le S.factorFirstCoefficients,
          H.pathLaw = S.common.physicalLaw ∧ H.HasStrongRealization (hT := A.T_pos) ∧
        H.HasPathwiseUniquenessIn (hT := A.T_pos) (Ioi 0) :=
  positive_factor_calibrated_strong_realization_core A P F μ I.toData hρ

/-- The positive profile started at a deterministic point with positive
factor. Every required initial moment is finite for this point law. -/
theorem positive_factor_calibrated_strong_realization_point
    (A : LocalVariance) (P : PositiveParameters) (F : PositiveInput A P)
    (x₀ y₀ : ℝ) (hy₀ : 0 < y₀)
    (hρ : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ univ ×ˢ Ioi (0 : ℝ) →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 A.T, ∀ x y z, (x,z) ∈ K → (y,z) ∈ K →
        |F.rho (t,(x,z)) - F.rho (t,(y,z))| ≤ L * |x-y|) :
    let μ : ProbabilityMeasure (ℝ × ℝ) := ⟨Measure.dirac (x₀,y₀),inferInstance⟩
    ∃ (I : PositiveInitialData P μ) (S : PositiveFactorWeakSolution A P F μ I),
      PositiveSobolevRegularity A.T P.nu P.gstar S.pPhysical ∧
        ∃ H : (F.coefficients 0).SpecifiedCanonicalFactorFirstWeakLaw A.T_pos.le S.factorFirstCoefficients,
          H.pathLaw = S.common.physicalLaw ∧ H.HasStrongRealization (hT := A.T_pos) ∧
            H.HasPathwiseUniquenessIn (hT := A.T_pos) (Ioi 0) := by
  intro μ
  have I : PositiveInitialData P μ := by
    refine ⟨?_,?_,?_,?_⟩
    · change ∀ᵐ z ∂Measure.dirac (x₀,y₀), 0 < z.2
      exact (ae_dirac_iff (measurableSet_lt measurable_const measurable_snd)).2 hy₀
    · intro m _
      change Integrable (fun z : ℝ × ℝ => z.2^m) (Measure.dirac (x₀,y₀))
      exact integrable_dirac (by simp)
    · intro p _ _
      change Integrable (fun z : ℝ × ℝ => z.2^(-p)) (Measure.dirac (x₀,y₀))
      exact integrable_dirac (by simp)
    · change Integrable (fun z : ℝ × ℝ => Real.exp z.1) (Measure.dirac (x₀,y₀))
      exact integrable_dirac (by simp)
  obtain ⟨S,hS⟩ := positive_factor_calibrated_strong_realization_core A P F μ I hρ
  exact ⟨I,S,hS⟩

end LSV.PositiveFactor
