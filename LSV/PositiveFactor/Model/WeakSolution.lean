/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveReconstruction
import LSV.PositiveFactor.Scaffold.OriginalIntegrandCongruence

/-! The canonical weak solution and stochastic-integral certificates for positive factors. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace LSV.PositiveFactor
noncomputable section
open Scaffold LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues

export Scaffold (PositiveParameters PositiveInput PositiveInitial PositiveInitialData PositivePath PositiveSobolevRegularity)

abbrev PositiveScalarPath (T : ℝ) := C(Icc (0 : ℝ) T, ℝ)

/-- The target scalar marginal on the actual finite horizon. -/
abbrev positiveScalarMarginal (A : LocalVariance)
    (Q : ProbabilityMeasure (PositiveScalarPath A.T))
    (t : Icc (0 : ℝ) A.T) : ProbabilityMeasure ℝ :=
  scalarPathMarginal A.T A.T_pos.le Q t

/-- A single law carries every conclusion. The completed Borel integrands
are certificates of actual stochastic integrals; `original_coefficients`
identifies them simultaneously on a full-probability event, and
`original_equations` gives the original time integrals. No independence of
initial coordinates or differentiability of the drift is imposed. -/
structure PositiveFactorWeakSolution (A : LocalVariance) (P : PositiveParameters)
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I : PositiveInitialData P μ) where
  scalarLaw : ProbabilityMeasure (PositiveScalarPath A.T)
  scalarW : Icc (0 : ℝ) A.T → PositiveScalarPath A.T → ℝ
  scalarBrownian : FiniteHorizonBrownian A.T A.T_pos.le (scalarLaw : Measure _)
    (scalarNaturalPathFiltration A.T) scalarW
  scalarIto : (F.coefficients 0).IsScalarItoSolution A.T_pos.le (scalarLaw : Measure _)
    (scalarNaturalPathFiltration A.T) scalarW id
  scalarScore : HasScalarScoreDensityCurve (scalarPathMarginal A.T A.T_pos.le scalarLaw) A.a A.T
  scalarInitial : positiveScalarMarginal A scalarLaw ⟨0,le_rfl,A.T_pos.le⟩ = μ.map Prod.fst
  common : PrimitiveCommon F μ I (positiveScalarMarginal A scalarLaw)
  initial : common.physicalLaw.map (fun u => u ⟨0,le_rfl,A.T_pos.le⟩) = μ
  positive_paths : ∀ᵐ u ∂(common.physicalLaw : Measure (PositivePath A.T)),
    ∀ t : Icc (0 : ℝ) A.T, 0 < (u t).2
  occupation_physical : occupation A.T A.T_pos.le common.physicalLaw =
    (positiveCylinder A.T).withDensity (fun w => ENNReal.ofReal (physicalOccupationDensity common.density w))
  density_measurable : Measurable (physicalOccupationDensity common.density)
  density_nonnegative : ∀ w, 0 ≤ physicalOccupationDensity common.density w
  density_integrable : Integrable (physicalOccupationDensity common.density) (positiveCylinder A.T)
  moment_measurable : Measurable (F.originalMoment μ I common)
  moment_positive : ∀ tx, 0 < F.originalMoment μ I common tx
  conditional :
    let Q := (common.physicalLaw : Measure (PositivePath A.T))
    let Z := fun (t : ℝ) (u : PositivePath A.T) => u (scalarTimeClamp A.T A.T_pos.le t)
    let M := F.originalMoment μ I common
    ∀ᵐ t ∂compactTimeMeasure A.T,
      Integrable (fun u => F.v (t,(Z t u).2)) Q ∧
      Integrable (fun u => M (t,(Z t u).1)) Q ∧
      (fun u => M (t,(Z t u).1)) =ᵐ[Q]
        Q[(fun u => F.v (t,(Z t u).2)) | MeasurableSpace.comap (fun u => (Z t u).1) inferInstance]
  exact_quotient :
    let Q := (common.physicalLaw : Measure (PositivePath A.T))
    let Z := fun (t : ℝ) (u : PositivePath A.T) => u (scalarTimeClamp A.T A.T_pos.le t)
    ∀ᵐ t ∂compactTimeMeasure A.T, ∀ᵐ u ∂Q,
      (F.targetField μ I common).covariance 0 (t,Z t u) =
        A.a (t,(Z t u).1)*F.v (t,(Z t u).2)/
          (Q[(fun u => F.v (t,(Z t u).2)) | MeasurableSpace.comap (fun u => (Z t u).1) inferInstance]) u
  drift_integrable : ∀ i, Integrable ((F.targetField μ I common).drift i)
    (occupation A.T A.T_pos.le common.physicalLaw)
  covariance_integrable : ∀ i, Integrable ((F.targetField μ I common).covariance i)
    (occupation A.T A.T_pos.le common.physicalLaw)
  compact_problem : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Martingale ((F.targetField μ I common).pathGeneratorCompensated φ A.T A.T_pos.le)
      (planarNaturalPathFiltration A.T) (common.physicalLaw : Measure (PositivePath A.T))
  calibrated : ∀ t : Icc (0 : ℝ) A.T,
    (planarPathMarginal A.T A.T_pos.le common.physicalLaw t).map Prod.fst = positiveScalarMarginal A scalarLaw t
  stateAdapted : StronglyAdapted (completedNatural A.T common.physicalLaw)
    (fun t (u : PositivePath A.T) => u t)
  priceMartingale : Martingale (fun t (u : PositivePath A.T) => Real.exp (u t).1)
    (completedNatural A.T common.physicalLaw) (common.physicalLaw : Measure (PositivePath A.T))
  price_mean : ∀ t : Icc (0 : ℝ) A.T,
    Integrable (fun u : PositivePath A.T => Real.exp (u t).1) (common.physicalLaw : Measure _) ∧
    (∫ u : PositivePath A.T, Real.exp (u t).1 ∂(common.physicalLaw : Measure _)) =
      ∫ w, Real.exp w.1 ∂(μ : Measure (ℝ × ℝ))
  W : PositivePath A.T → PositiveScalarPath A.T
  B : PositivePath A.T → PositiveScalarPath A.T
  U : PositivePath A.T → PositiveScalarPath A.T
  V : PositivePath A.T → PositiveScalarPath A.T
  priceBrownian : FiniteHorizonBrownian A.T A.T_pos.le (common.physicalLaw : Measure _)
    (completedNatural A.T common.physicalLaw) (fun t u => W u t)
  factorBrownian : FiniteHorizonBrownian A.T A.T_pos.le (common.physicalLaw : Measure _)
    (completedNatural A.T common.physicalLaw) (fun t u => B u t)
  correlation :
    let d := F.coefficients 0
    Martingale (fun t u => W u t*B u t-d.bracketDensityPrimitive
      (d.progressiveRealExtension A.T_pos.le (fun t u => F.correlationField (t.1,u t))) t u)
      (completedNatural A.T common.physicalLaw) (common.physicalLaw : Measure _)
  priceIto :
    let d := F.coefficients 0
    d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le (common.physicalLaw : Measure _)
      (completedNatural A.T common.physicalLaw) (fun t u => W u t)
      (d.progressiveRealExtension A.T_pos.le (fun t u => Real.sqrt (F.priceField μ I common (t.1,u t)))) U
  factorIto :
    let d := F.coefficients 0
    d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le (common.physicalLaw : Measure _)
      (completedNatural A.T common.physicalLaw) (fun t u => B u t)
      (d.progressiveRealExtension A.T_pos.le (fun t u => Real.sqrt (F.factorField (t.1,u t)))) V
  original_coefficients : ∀ᵐ u ∂(common.physicalLaw : Measure (PositivePath A.T)),
    ∀ t : Icc (0 : ℝ) A.T, 0 < (u t).2 ∧
      F.priceField μ I common (t.1,u t) = A.a (t.1,(u t).1)*F.v (t.1,(u t).2)/F.originalMoment μ I common (t.1,(u t).1) ∧
      Real.sqrt (F.factorField (t.1,u t)) = F.s (t.1,(u t).2)*Real.sqrt (u t).2 ∧
      F.driftField (t.1,u t) = F.mu (t.1,(u t).2) ∧
      F.correlationField (t.1,u t) = F.rho (t.1,u t)
  original_equations :
    let d := F.coefficients 0
    let Z := fun (s : ℝ) (u : PositivePath A.T) => u (scalarTimeClamp A.T A.T_pos.le s)
    ∀ᵐ u ∂(common.physicalLaw : Measure (PositivePath A.T)), ∀ t : Icc (0 : ℝ) A.T,
      0 < (u t).2 ∧
      (u t).1 = (u ⟨0,le_rfl,A.T_pos.le⟩).1 -
        (∫ s in Ioc 0 t.1, A.a (s,(Z s u).1)*F.v (s,(Z s u).2)/F.originalMoment μ I common (s,(Z s u).1))/2 + U u t ∧
      (u t).2 = (u ⟨0,le_rfl,A.T_pos.le⟩).2 + (∫ s in Ioc 0 t.1, F.mu (s,(Z s u).2)) + V u t ∧
      d.bracketDensityPrimitive (d.progressiveRealExtension A.T_pos.le
        (fun t u => F.correlationField (t.1,u t))) t u = ∫ s in Ioc 0 t.1, F.rho (s,Z s u)

/-- The physical density is not chosen anew for the Sobolev conclusion. -/
def PositiveFactorWeakSolution.pPhysical {A : LocalVariance} {P : PositiveParameters}
    {F : PositiveInput A P} {μ : ProbabilityMeasure (ℝ × ℝ)} {I : PositiveInitialData P μ}
    (S : PositiveFactorWeakSolution A P F μ I) : PositiveSpaceTime → ℝ :=
  physicalOccupationDensity S.common.density

section OriginalCertificates
variable {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {I : PositiveInitialData P μ}
variable (S : PositiveFactorWeakSolution A P F μ I)

/-- The literal original price integrand, on the full canonical space.
Values on null paths are immaterial by the proved path-a.e. congruence. -/
def PositiveFactorWeakSolution.originalPriceAmplitude : PositiveSpaceTime → ℝ :=
  fun w => Real.sqrt (A.a (w.1,w.2.1)*F.v (w.1,w.2.2)/F.originalMoment μ I S.common (w.1,w.2.1))

theorem PositiveFactorWeakSolution.originalPriceAmplitude_measurable : Measurable S.originalPriceAmplitude := by
  exact (((A.measurable_a.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (F.v_measurable.comp (measurable_fst.prodMk measurable_snd.snd))).div
    (S.moment_measurable.comp (measurable_fst.prodMk measurable_snd.fst))).sqrt

/-- Actual stochastic-integral certificate with the original calibrated
amplitude, not merely a coefficient comparison on positive states. -/
theorem PositiveFactorWeakSolution.priceIto_original :
    let d := F.coefficients 0
    d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le (S.common.physicalLaw : Measure _)
      (completedNatural A.T S.common.physicalLaw) (fun t u => S.W u t)
      (d.progressiveRealExtension A.T_pos.le (fun t u => S.originalPriceAmplitude (t.1,u t))) S.U := by
  intro d
  apply S.priceIto.congr_integrand_path_ae
  · exact relativeCompletedFiltration_idempotent _ _
  · exact d.progressiveRealExtension_measurable A.T_pos.le (planarNaturalPathFiltration A.T) _
      (planarPathCoefficient_progressive A.T _ S.originalPriceAmplitude_measurable)
  · filter_upwards [S.original_coefficients] with u hu
    exact ae_of_all _ (fun s => congrArg Real.sqrt (hu (scalarTimeClamp A.T A.T_pos.le s)).2.1)

/-- Actual stochastic-integral certificate with s(t,Y) sqrt(Y). -/
theorem PositiveFactorWeakSolution.factorIto_original :
    let d := F.coefficients 0
    d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le (S.common.physicalLaw : Measure _)
      (completedNatural A.T S.common.physicalLaw) (fun t u => S.B u t)
      (d.progressiveRealExtension A.T_pos.le
        (fun t u => F.s (t.1,(u t).2)*Real.sqrt (u t).2)) S.V := by
  intro d
  apply S.factorIto.congr_integrand_path_ae
  · exact relativeCompletedFiltration_idempotent _ _
  · have hm : Measurable (fun w : PositiveSpaceTime => F.s (w.1,w.2.2)*Real.sqrt w.2.2) :=
      (F.s_measurable.comp (measurable_fst.prodMk measurable_snd.snd)).mul measurable_snd.snd.sqrt
    exact d.progressiveRealExtension_measurable A.T_pos.le (planarNaturalPathFiltration A.T) _
      (planarPathCoefficient_progressive A.T _ hm)
  · filter_upwards [S.original_coefficients] with u hu
    exact ae_of_all _ (fun s => (hu (scalarTimeClamp A.T A.T_pos.le s)).2.2.1)

/-- Literal variable-correlation martingale; the compensator is the
integral of rho(t,X_t,Y_t) itself. -/
theorem PositiveFactorWeakSolution.correlation_original :
    let Z := fun (s : ℝ) (u : PositivePath A.T) => u (scalarTimeClamp A.T A.T_pos.le s)
    Martingale (fun (t : Icc (0 : ℝ) A.T) u => S.W u t*S.B u t-
      ∫ s in Ioc 0 t.1, F.rho (s,Z s u))
      (completedNatural A.T S.common.physicalLaw) (S.common.physicalLaw : Measure _) := by
  intro Z
  let d := F.coefficients 0
  let ℱ := completedNatural A.T S.common.physicalLaw
  have hp : IsStronglyProgressive ℱ (fun t u => F.rho (t.1,u t)) := by
    intro t
    exact (planarPathCoefficient_progressive A.T _ F.rho_measurable t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration _ _ t)))
  have hA := d.progressivePrimitive_adapted A.T_pos.le ℱ _ hp
  have hEq :
      (fun (t : Icc (0 : ℝ) A.T) u => ∫ s in Ioc 0 t.1, F.rho (s,Z s u)) =
        (fun (t : Icc (0 : ℝ) A.T) u => ∫ s in Ioc 0 t.1,
          d.progressiveRealExtension A.T_pos.le (fun t u => F.rho (t.1,u t)) s u) := by
    funext t u
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have ht : s ∈ Icc 0 A.T := ⟨hs.1.le,hs.2.trans t.2.2⟩
    change F.rho (s,Z s u) = F.rho ((scalarTimeClamp A.T A.T_pos.le s).1, Z s u)
    rw [scalarTimeClamp_value A.T A.T_pos.le s ht]
  have hR : StronglyAdapted ℱ (fun (t : Icc (0 : ℝ) A.T) u => ∫ s in Ioc 0 t.1,F.rho (s,Z s u)) :=
    hEq.symm ▸ hA
  apply S.correlation.congr (fun t => ((S.priceBrownian.stronglyAdapted t).mul
    (S.factorBrownian.stronglyAdapted t)).sub (hR t))
  intro t
  filter_upwards [S.original_equations] with u hu
  rw [(hu t).2.2.2]
  rfl

end OriginalCertificates

end
end LSV.PositiveFactor
