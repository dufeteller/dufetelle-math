/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Model.PositiveFactorCoefficients
import LSV.Heston.Model.WeakSolution
import LSV.Heston.Model.SobolevRegularity
import LSV.MainTheorems.PositiveFactorCalibratedWeakExistence

/-! Specialize the positive-factor limit to the public Heston solution interface. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open LSV.HestonPreparation LSV.PositiveFactor LSV.PositiveFactor.Scaffold

private theorem cir_positive_ell (A : LocalVariance) (P : CIRParameters) (w : CoefficientSpace) :
    ((P.positiveInput A).coefficients 0).ell w = w.2.2 := by
  change Real.log (Real.exp (-(0 : ℝ)) * Real.exp w.2.2) = w.2.2
  rw [neg_zero, Real.exp_zero, one_mul, Real.log_exp]

private theorem cir_physical_fields_agree (A : LocalVariance) (P : CIRParameters)
    (p : PositiveSpaceTime → ℝ) (hp : Measurable p)
    (w : PositiveSpaceTime) (ht : w.1 ∈ Icc 0 A.T) :
    let F := P.positiveInput A
    let d := F.coefficients 0
    let M := positiveModelMoment d p
    let H := physicalField (regularized_coefficients A P 0) P.kappa P.theta P.xi P.rho M
      (positive_model_moment_measurable d p hp)
    let G := positiveModelField d p hp F.mu F.s F.mu_measurable F.s_measurable
    (∀ i, H.drift i w = G.drift i w) ∧ (∀ i, H.covariance i w = G.covariance i w) := by
  intro F d M H G
  have ht' : w.1 ∈ Icc 0 d.T := ht
  have hprice : effectivePhysicalVariance (regularized_coefficients A P 0) M w =
      positivePriceVariance d M w := by
    unfold effectivePhysicalVariance positivePriceVariance
    rw [show d.ell (w.1,(w.2.1,Real.log (repairFactor w.2.2))) =
      Real.log (repairFactor w.2.2) from cir_positive_ell A P _,
      Real.exp_log (repairFactor_pos _)]
    rfl
  have hfactor : P.xi^2 * repairFactor w.2.2 =
      positiveFactorVariance (positiveSafeS d F.s) w := by
    unfold positiveFactorVariance positiveSafeS
    rw [ite_eq_left ht']
    rfl
  have hρ : P.rho = positiveCompletedCorrelation d w := by
    unfold positiveCompletedCorrelation
    rw [ite_eq_left ht']
    rfl
  constructor
  · intro i
    fin_cases i
    · exact congrArg (fun v : ℝ => -v/2) hprice
    · rfl
  · intro i
    fin_cases i
    · exact hprice
    · exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hρ (congrArg Real.sqrt hprice))
        (congrArg Real.sqrt hfactor)
    · exact hfactor

theorem hestonSobolevRegularity_iff_positive (T ν : ℝ) (p : PositiveSpaceTime → ℝ) :
    HestonSobolevRegularity T ν p ↔ PositiveSobolevRegularity T ν 1 p := by
  simp only [HestonSobolevRegularity, PositiveSobolevRegularity, add_comm 1 ν]

variable {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
variable {I : PositiveInitialData P.positiveParameters μ}

private def cirAnalyticCertificate
    (S : PositiveFactorWeakSolution A P.positiveParameters (P.positiveInput A) μ I) :
    AnalyticCertificate (regularized_coefficients A P 0) A.T_pos
      P.kappa P.theta P.xi P.rho μ := by
  let F := P.positiveInput A
  let d := regularized_coefficients A P 0
  let Q := S.common.physicalLaw
  let M := positiveModelMoment (F.coefficients 0) S.common.density
  have hM : Measurable M :=
    positive_model_moment_measurable _ _ S.common.measurable
  let c := physicalField d P.kappa P.theta P.xi P.rho M hM
  let g := F.targetField μ I S.common
  have he (w : PositiveSpaceTime) (ht : w.1 ∈ Icc 0 A.T) :
      (∀ i, c.drift i w = g.drift i w) ∧ (∀ i, c.covariance i w = g.covariance i w) :=
    cir_physical_fields_agree A P S.common.density S.common.measurable w ht
  have ht : ∀ᵐ w ∂occupation A.T A.T_pos.le Q, w.1 ∈ Icc 0 A.T := by
    unfold occupation
    exact Measure.ae_compProd_of_ae_fst _ measurableSet_Icc (ae_restrict_mem measurableSet_Icc)
  have hcD (i : Fin 2) : Integrable (c.drift i) (occupation A.T A.T_pos.le Q) :=
    (S.drift_integrable i).congr (ht.mono fun w hw => ((he w hw).1 i).symm)
  have hcC (i : Fin 3) : Integrable (c.covariance i) (occupation A.T A.T_pos.le Q) :=
    (S.covariance_integrable i).congr (ht.mono fun w hw => ((he w hw).2 i).symm)
  have hG (φ : ℝ × ℝ → ℝ) :
      c.pathGeneratorCompensated φ A.T A.T_pos.le =
          g.pathGeneratorCompensated φ A.T A.T_pos.le := by
    funext t u
    unfold PlanarCoefficientField.pathGeneratorCompensated
    congr 1
    unfold planarPathCoefficientIntegral
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    let w : PositiveSpaceTime := (s, u (scalarTimeClamp A.T A.T_pos.le s))
    change c.generator φ w = g.generator φ w
    have e := he w ⟨hs.1.le, hs.2.trans t.2.2⟩
    simp only [PlanarCoefficientField.generator_formula, e.1 0, e.1 1, e.2 0, e.2 1, e.2 2]
  let J := S.scalarIto.integral
  refine {
    P := Q
    Plog := S.common.pathLaw
    pLog := S.common.density
    pPhysical := S.pPhysical
    pLog_measurable := S.common.measurable
    pPhysical_measurable := S.density_measurable
    pLog_nonnegative := S.common.nonnegative
    pPhysical_nonnegative := S.density_nonnegative
    pLog_integrable := S.common.integrable
    pPhysical_integrable := S.density_integrable
    physical_pushforward := rfl
    occupation_log := S.common.occupation
    occupation_physical := S.occupation_physical
    initial := S.initial
    positive_paths := S.positive_paths
    M := M
    M_measurable := hM
    M_positive := positive_model_moment_pos _ _
    conditional := ?_
    drift_integrable := hcD
    covariance_integrable := hcC
    compact_problem := ?_
    scalarLaw := S.scalarLaw
    scalarW := S.scalarW
    scalarBrownian := S.scalarBrownian
    scalarIto := ⟨S.scalarIto.measurable, S.scalarIto.adapted,
      J.integrand_measurable, J.integrand_bounded, J.integral_memLp, J.approximation⟩
    scalarScore := S.scalarScore
    exact_marginals := S.calibrated
    price_integrable := fun t => (S.price_mean t).1
    price_constant_expectation := fun s t _ => (S.price_mean t).2.trans (S.price_mean s).2.symm
  }
  · let Qm := (Q : Measure (Path A.T))
    let Z := fun (t : ℝ) (u : Path A.T) => u (scalarTimeClamp A.T A.T_pos.le t)
    change ∀ᵐ t ∂compactTimeMeasure A.T,
      Integrable (fun u => (Z t u).2) Qm ∧ Integrable (fun u => M (t,(Z t u).1)) Qm ∧
        (fun u => M (t,(Z t u).1)) =ᵐ[Qm]
          Qm[(fun u => (Z t u).2) | MeasurableSpace.comap (fun u => (Z t u).1) inferInstance]
    have heM : F.originalMoment μ I S.common = M := by
      funext tx
      change Real.exp (0 : ℝ) * M tx = M tx
      rw [Real.exp_zero, one_mul]
    have h := S.conditional
    change ∀ᵐ t ∂compactTimeMeasure A.T,
      Integrable (fun u => (Z t u).2) Qm ∧
        Integrable (fun u => F.originalMoment μ I S.common (t,(Z t u).1)) Qm ∧
        (fun u => F.originalMoment μ I S.common (t,(Z t u).1)) =ᵐ[Qm]
          Qm[(fun u => (Z t u).2) | MeasurableSpace.comap (fun u => (Z t u).1) inferInstance] at h
    simpa only [heM] using h
  · intro φ hφ hφc
    change Martingale (c.pathGeneratorCompensated φ A.T A.T_pos.le)
      (planarNaturalPathFiltration A.T) (Q : Measure _)
    rw [hG]
    exact S.compact_problem φ hφ hφc

/-- View the common positive-factor law and its density as a Heston solution. -/
theorem heston_solution_of_positive_factor
    (S : PositiveFactorWeakSolution A P.positiveParameters (P.positiveInput A) μ I) :
    ∃ H : HestonWeakSolution A P μ, H.analytic.P = S.common.physicalLaw ∧
      H.analytic.pPhysical = S.pPhysical := by
  let E := cirAnalyticCertificate S
  letI : Fact ((0 : ℝ) ≤ (regularized_coefficients A P 0).T) := ⟨A.T_pos.le⟩
  obtain ⟨H, hH⟩ := assemble_core_from_analytic_certificate (regularized_coefficients A P 0)
    A.T_pos P.kappa P.theta P.xi P.rho P.xi_pos P.rho_bound μ E
  refine ⟨H, ?_, ?_⟩
  · exact congrArg (fun C => C.P) hH
  · exact congrArg (fun C => C.pPhysical) hH

end
end LSV.Heston
