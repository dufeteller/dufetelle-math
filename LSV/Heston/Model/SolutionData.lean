/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Model.PhysicalCoefficients
import LSV.Heston.Model.PathPositivity

/-! Proposed exact bridge from E1/E2/E4 analytic certificates to K0.
All fields of AnalyticCertificate are obligations of earlier tasks, not
hypotheses of the final Heston theorem. The public theorem must construct
this object (including the scalar Ito witness) from the original data.
The entire assembly uses one P, one M and the actual target a of d. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
namespace LSV.HestonPreparation
noncomputable section

structure AnalyticCertificate (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (κ θ ξ ρ : ℝ) (μ₀ : ProbabilityMeasure (ℝ×ℝ)) where
  P : ProbabilityMeasure (Path d.T)
  Plog : ProbabilityMeasure (Path d.T)
  pLog : ℝ×(ℝ×ℝ)→ℝ
  pPhysical : ℝ×(ℝ×ℝ)→ℝ
  pLog_measurable : Measurable pLog
  pPhysical_measurable : Measurable pPhysical
  pLog_nonnegative : ∀w,0≤pLog w
  pPhysical_nonnegative : ∀w,0≤pPhysical w
  pLog_integrable : Integrable pLog ((compactTimeMeasure d.T).prod volume)
  pPhysical_integrable : Integrable pPhysical ((compactTimeMeasure d.T).prod volume)
  physical_pushforward : P=Plog.map physicalPath
  occupation_log : occupation d.T hT.le Plog =
    ((compactTimeMeasure d.T).prod volume).withDensity (fun w=>ENNReal.ofReal (pLog w))
  occupation_physical : occupation d.T hT.le P =
    ((compactTimeMeasure d.T).prod volume).withDensity (fun w=>ENNReal.ofReal (pPhysical w))
  initial : P.map (fun u=>u ⟨0,le_rfl,hT.le⟩)=μ₀
  positive_paths : ∀ᵐu∂(P:Measure (Path d.T)),∀t:Icc (0:ℝ) d.T,0<(u t).2
  M : ℝ×ℝ→ℝ
  M_measurable : Measurable M
  M_positive : ∀tx,0<M tx
  conditional : let μ : Measure (Path d.T) := P
    let Z := fun (t:ℝ) (u:Path d.T)=>u (scalarTimeClamp d.T hT.le t)
    ∀ᵐt∂compactTimeMeasure d.T,
      Integrable (fun u=>(Z t u).2) μ ∧ Integrable (fun u=>M (t,(Z t u).1)) μ ∧
      (fun u=>M (t,(Z t u).1)) =ᵐ[μ]
        μ[fun u=>(Z t u).2 | MeasurableSpace.comap (fun u=>(Z t u).1) inferInstance]
  drift_integrable : ∀i,Integrable ((physicalField d κ θ ξ ρ M M_measurable).drift i) (occupation d.T hT.le P)
  covariance_integrable : ∀i,Integrable ((physicalField d κ θ ξ ρ M M_measurable).covariance i) (occupation d.T hT.le P)
  compact_problem : ∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
    Martingale ((physicalField d κ θ ξ ρ M M_measurable).pathGeneratorCompensated φ d.T hT.le)
      (planarNaturalPathFiltration d.T) (P:Measure (Path d.T))
  scalarLaw : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)
  scalarW : Icc (0:ℝ) d.T→C(Icc (0:ℝ) d.T,ℝ)→ℝ
  scalarBrownian : FiniteHorizonBrownian d.T hT.le (scalarLaw:Measure _) (scalarNaturalPathFiltration d.T) scalarW
  scalarIto : d.IsScalarItoSolution hT.le (scalarLaw:Measure _) (scalarNaturalPathFiltration d.T) scalarW id
  scalarScore : HasScalarScoreDensityCurve (scalarPathMarginal d.T hT.le scalarLaw) d.a d.T
  exact_marginals : ∀t:Icc (0:ℝ) d.T,
    (planarPathMarginal d.T hT.le P t.1).map Prod.fst=scalarPathMarginal d.T hT.le scalarLaw t.1
  -- E4 proves these by exact marginals and the already established scalar price martingale.
  price_integrable : ∀t:Icc (0:ℝ) d.T,Integrable (fun u=>(Real.exp (u t).1)) (P:Measure (Path d.T))
  price_constant_expectation : ∀s t:Icc (0:ℝ) d.T,s≤t→
    (∫u,Real.exp (u t).1 ∂(P:Measure (Path d.T)))=(∫u,Real.exp (u s).1 ∂(P:Measure (Path d.T)))

-- Preserve the actual data, including log law for phase R. This certificate
-- has only the downstream stochastic conclusions as new fields.
structure AssembledCore (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    [Fact ((0:ℝ)≤d.T)] (κ θ ξ ρ : ℝ) (μ₀ : ProbabilityMeasure (ℝ×ℝ)) where
  analytic : AnalyticCertificate d hT κ θ ξ ρ μ₀
  stateAdapted : StronglyAdapted (completedNatural d.T analytic.P)
    (fun t (u:Path d.T)=>u t)
  priceMartingale : Martingale (fun t (u:Path d.T)=>Real.exp (u t).1)
    (completedNatural d.T analytic.P) (analytic.P:Measure (Path d.T))
  W : Path d.T→C(Icc (0:ℝ) d.T,ℝ)
  B : Path d.T→C(Icc (0:ℝ) d.T,ℝ)
  I : Path d.T→C(Icc (0:ℝ) d.T,ℝ)
  J : Path d.T→C(Icc (0:ℝ) d.T,ℝ)
  priceBrownian : FiniteHorizonBrownian d.T hT.le (analytic.P:Measure (Path d.T)) (completedNatural d.T analytic.P) (fun t u=>W u t)
  factorBrownian : FiniteHorizonBrownian d.T hT.le (analytic.P:Measure (Path d.T)) (completedNatural d.T analytic.P) (fun t u=>B u t)
  correlation : Martingale (fun t u=>W u t*B u t-d.bracketDensityPrimitive
    (d.progressiveRealExtension hT.le (fun _ _=>ρ)) t u)
      (completedNatural d.T analytic.P) (analytic.P:Measure (Path d.T))
  priceIto : d.IsContinuousLocalUnitClockItoIntegral hT.le (analytic.P:Measure (Path d.T))
    (completedNatural d.T analytic.P) (fun t u=>W u t)
    (d.progressiveRealExtension hT.le (fun t u=>Real.sqrt (covProcess d
      (physicalField d κ θ ξ ρ analytic.M analytic.M_measurable) 0 t u))) I
  factorIto : d.IsContinuousLocalUnitClockItoIntegral hT.le (analytic.P:Measure (Path d.T))
    (completedNatural d.T analytic.P) (fun t u=>B u t)
    (d.progressiveRealExtension hT.le (fun t u=>Real.sqrt (covProcess d
      (physicalField d κ θ ξ ρ analytic.M analytic.M_measurable) 2 t u))) J
  equations : let c:=physicalField d κ θ ξ ρ analytic.M analytic.M_measurable
    ∀ᵐu∂(analytic.P:Measure (Path d.T)),∀t:Icc (0:ℝ) d.T,
      0<(u t).2 ∧
      I u t=c.pathCompensated d.T hT.le 0 t u ∧
      J u t=c.pathCompensated d.T hT.le 1 t u

-- Full assembly of the downstream part of K0, no new analytic choice.
theorem assemble_core_from_analytic_certificate
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) [Fact ((0:ℝ)≤d.T)]
    (κ θ ξ ρ : ℝ) (hξ : 0<ξ) (hρ : |ρ|<1) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (A : AnalyticCertificate d hT κ θ ξ ρ μ₀) :
    ∃C:AssembledCore d hT κ θ ξ ρ μ₀,C.analytic=A := by
  let c:=physicalField d κ θ ξ ρ A.M A.M_measurable
  have ha : StronglyAdapted (completedNatural d.T A.P) (fun t (u:Path d.T)=>u t) := by
    have hn : StronglyAdapted (planarNaturalPathFiltration d.T) (fun t (u:Path d.T)=>u t) :=
      Filtration.stronglyAdapted_natural (fun t=>(by fun_prop : Continuous (fun u:Path d.T=>u t)).stronglyMeasurable)
    exact fun t=>(hn t).mono (le_relativeCompletedFiltration _ _ t)
  have hap : StronglyAdapted (completedNatural d.T A.P) (fun t (u:Path d.T)=>Real.exp (u t).1) :=
    fun t=>Real.continuous_exp.comp_stronglyMeasurable ((ha t).fst)
  have hi := compact_generator_integrable c _ A.drift_integrable A.covariance_integrable
  have hmart := price_martingale_of_compact_problem d hT c A.P hi A.compact_problem
    (physicalField_harmonic_drift d κ θ ξ ρ A.M A.M_measurable) hap A.price_integrable A.price_constant_expectation
  obtain ⟨W,B,I,J,hW,hB,hcorr,hI,hJ,hE⟩ := physical_sde_from_compact_problem d hT κ θ ξ ρ hξ hρ
    A.M A.M_measurable A.M_positive A.P A.drift_integrable A.covariance_integrable A.compact_problem A.positive_paths
  exact ⟨⟨A,ha,hmart,W,B,I,J,hW,hB,hcorr,hI,hJ,hE⟩,rfl⟩

end
end LSV.HestonPreparation
