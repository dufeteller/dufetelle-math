/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Model.BrownianReconstruction
import LSV.Heston.Model.Calibration
import LSV.Heston.Model.SolutionData

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
namespace LSV.Heston

noncomputable section

open HestonPreparation CommonDensityPathLimit

scoped instance hestonHorizonFact (A : LocalVariance) (P : CIRParameters) :
    Fact (0 ≤ (regularized_coefficients A P 0).T) :=
  ⟨A.T_pos.le⟩

/-- A weak Heston--LSV solution on the canonical physical path space.
The coefficient carrier supplies the original local variance; the field
in the solution uses the quotient by the conditional moment itself. -/
abbrev HestonWeakSolution (A : LocalVariance) (P : CIRParameters)
    (μ : ProbabilityMeasure (ℝ × ℝ)) :=
  @AssembledCore (regularized_coefficients A P 0) A.T_pos ⟨A.T_pos.le⟩
    P.kappa P.theta P.xi P.rho μ

/-- The selected common law and its fluxes are retained for the Sobolev proof. -/
structure HestonCoreWitness (A : LocalVariance) (P : CIRParameters)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))) where
  limit : CommonDensityPathLimit A P μ hpos hprice
  fluxes : PhysicalFluxLimits limit
  solution : HestonWeakSolution A P μ
  same_log_law : solution.analytic.Plog = limit.pathLaw
  same_physical_law : solution.analytic.P = limit.physicalLaw
  same_log_density : solution.analytic.pLog = limit.density
  same_physical_density : solution.analytic.pPhysical = physicalOccupationDensity limit.density
  same_moment : solution.analytic.M = limit.M

/-- Construct the core witness from the original local variance, CIR
parameters and initial integrability alone. -/
theorem heston_core_witness (A : LocalVariance) (P : CIRParameters)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    Nonempty (HestonCoreWitness A P μ hpos hprice) := by
  obtain ⟨C⟩ := common_density_path_limit A P μ hpos hprice hpositive hinverse
  let d := regularized_coefficients A P 0
  let : Fact ((0 : ℝ) ≤ d.T) := ⟨A.T_pos.le⟩
  have L := physical_flux_convergence C hpositive hinverse
  have hC := completed_physical_coefficients C L
  have hn := physicalPath_map_positive A.T C.pathLaw
  have hcal := exact_calibration_and_price_martingale C L
  have hInit : C.physicalLaw.map (fun u => u ⟨0,le_rfl,A.T_pos.le⟩) = μ := by
    rw [physicalLaw, physicalPath_map_eval, C.initial]
    exact (initial_log_approximation μ hpos).physical_limit
  let E : AnalyticCertificate d A.T_pos P.kappa P.theta P.xi P.rho μ := {
    P := C.physicalLaw
    Plog := C.pathLaw
    pLog := C.density
    pPhysical := physicalOccupationDensity C.density
    pLog_measurable := C.measurable
    pPhysical_measurable := physicalOccupationDensity_measurable C.measurable
    pLog_nonnegative := C.nonnegative
    pPhysical_nonnegative := physicalOccupationDensity_nonnegative C.nonnegative
    pLog_integrable := C.integrable
    pPhysical_integrable := physicalOccupationDensity_integrable _ C.measurable C.nonnegative C.integrable
    physical_pushforward := rfl
    occupation_log := C.occupation
    occupation_physical := physicalPath_pushforward_occupation_density A.T A.T_pos.le
      C.pathLaw C.density C.measurable C.occupation
    initial := hInit
    positive_paths := hn
    M := C.M
    M_measurable := C.M_measurable
    M_positive := C.M_positive
    conditional := hC.2.2.2.2
    drift_integrable := hC.2.2.1
    covariance_integrable := hC.2.2.2.1
    compact_problem := physical_limit_martingale_problem C L
    scalarLaw := C.scalarPathLaw
    scalarW := C.scalarBrownian
    scalarBrownian := C.scalar_brownian
    scalarIto := C.scalar_ito
    scalarScore := C.scalar_density
    exact_marginals := hcal.1
    price_integrable := fun t => (C.physical_exp_moment t).1
    price_constant_expectation := fun s t _ =>
      ((C.physical_exp_moment t).2).trans (C.physical_exp_moment s).2.symm
  }
  obtain ⟨W,B,I,J,hW,hB,hcorr,hI,hJ,hE⟩ := physical_brownian_reconstruction C L
  have ha : StronglyAdapted (completedNatural A.T C.physicalLaw)
      (fun t (u : Path A.T) => u t) := by
    have hh : StronglyAdapted (planarNaturalPathFiltration A.T) (fun t (u : Path A.T) => u t) :=
      Filtration.stronglyAdapted_natural
        (fun t => (by fun_prop : Continuous (fun u : Path A.T => u t)).stronglyMeasurable)
    exact fun t => (hh t).mono (le_relativeCompletedFiltration _ _ t)
  let S : HestonWeakSolution A P μ := ⟨E,ha,hcal.2,W,B,I,J,hW,hB,hcorr,hI,hJ,hE⟩
  exact ⟨⟨C,L,S,rfl,rfl,rfl,rfl,rfl⟩⟩

/-- Weak existence and exact calibration for the Heston--LSV quotient under
the original assumptions, for an arbitrary admissible joint initial law. -/
theorem heston_calibrated_weak_existence_core (A : LocalVariance) (P : CIRParameters)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    Nonempty (HestonWeakSolution A P μ) := by
  obtain ⟨W⟩ := heston_core_witness A P μ hpos hprice hpositive hinverse
  exact ⟨W.solution⟩

/-- Expand the compensated coordinates into the two original integral
equations, on the same event at every time. -/
theorem HestonWeakSolution.original_equations
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
    (S : HestonWeakSolution A P μ) :
    let Z := fun (s : ℝ) (u : Path A.T) => u (scalarTimeClamp A.T A.T_pos.le s)
    ∀ᵐ u ∂S.analytic.P.toMeasure, ∀ t : Icc (0 : ℝ) A.T,
      0 < (u t).2 ∧
      (u t).1 = (u ⟨0,le_rfl,A.T_pos.le⟩).1 -
        (∫ s in Ioc 0 t.1, A.a (s,(Z s u).1)*(Z s u).2/S.analytic.M (s,(Z s u).1))/2 +
        S.I u t ∧
      (u t).2 = (u ⟨0,le_rfl,A.T_pos.le⟩).2 +
        (∫ s in Ioc 0 t.1, P.kappa*(P.theta-(Z s u).2)) + S.J u t := by
  intro Z
  let d := regularized_coefficients A P 0
  let c := physicalField d P.kappa P.theta P.xi P.rho S.analytic.M S.analytic.M_measurable
  filter_upwards [S.equations] with u hu
  intro t
  refine ⟨(hu t).1, ?_, ?_⟩
  · have hh : S.I u t = c.pathCompensated A.T A.T_pos.le 0 t u := (hu t).2.1
    have hD : planarPathCoefficientIntegral (c.drift 0) A.T A.T_pos.le t u =
        -(∫ s in Ioc 0 t.1, A.a (s,(Z s u).1)*(Z s u).2/S.analytic.M (s,(Z s u).1))/2 := by
      unfold planarPathCoefficientIntegral
      rw [← integral_neg, ← integral_div]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      exact congrArg (fun v : ℝ => -v/2)
        (physicalField_actual_variance d S.analytic.M s (Z s u).1 (Z s u).2
          ⟨hs.1.le,hs.2.trans t.2.2⟩ (hu _).1)
    change S.I u t = (u t).1-(u ⟨0,le_rfl,A.T_pos.le⟩).1-
      planarPathCoefficientIntegral (c.drift 0) A.T A.T_pos.le t u at hh
    rw [hD] at hh
    linarith only [hh]
  · have hh : S.J u t = c.pathCompensated A.T A.T_pos.le 1 t u := (hu t).2.2
    have hD : planarPathCoefficientIntegral (c.drift 1) A.T A.T_pos.le t u =
        ∫ s in Ioc 0 t.1, P.kappa*(P.theta-(Z s u).2) := by
      unfold planarPathCoefficientIntegral
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s _
      exact congrArg (fun y : ℝ => P.kappa*(P.theta-y)) (repairFactor_eq _ (hu _).1)
    change S.J u t = (u t).2-(u ⟨0,le_rfl,A.T_pos.le⟩).2-
      planarPathCoefficientIntegral (c.drift 1) A.T A.T_pos.le t u at hh
    rw [hD] at hh
    linarith only [hh]

theorem HestonWeakSolution.correlation_linear
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
    (S : HestonWeakSolution A P μ) :
    Martingale (fun (t : Icc (0 : ℝ) A.T) (u : Path A.T) =>
      S.W u t*S.B u t-P.rho*t.1)
      (completedNatural A.T S.analytic.P) S.analytic.P.toMeasure := by
  let d := regularized_coefficients A P 0
  have he (t : Icc (0 : ℝ) A.T) (u : Path A.T) :
      d.bracketDensityPrimitive (d.progressiveRealExtension A.T_pos.le (fun _ _ => P.rho)) t u =
        P.rho*t.1 := by
    simp [OriginalLSVCoefficientValues.bracketDensityPrimitive,
      OriginalLSVCoefficientValues.progressiveRealExtension, integral_const, measureReal_def,
      Real.volume_Ioc, t.2.1, mul_comm]
  have h := S.correlation
  change Martingale (fun (t : Icc (0 : ℝ) A.T) (u : Path A.T) =>
    S.W u t*S.B u t-d.bracketDensityPrimitive
      (d.progressiveRealExtension A.T_pos.le (fun _ _ => P.rho)) t u)
    (completedNatural A.T S.analytic.P) S.analytic.P.toMeasure at h
  simp_rw [he] at h
  exact h

end
end LSV.Heston
