/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveOriginalConditional
import LSV.PositiveFactor.Scaffold.PrimitiveLimitEnergy

/-! instantiate the Brownian reconstruction, original coefficient
identification, initial law and true price martingale. Draft scripts. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {A : LocalVariance} {P : PositiveParameters}
variable (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
variable {q : Icc (0 : ℝ) A.T → ProbabilityMeasure ℝ}

def PositiveInput.priceField (C : PrimitiveCommon F μ I q) : PositiveSpaceTime → ℝ :=
  positivePriceVariance (F.coefficients 0) (positiveModelMoment (F.coefficients 0) C.density)

def PositiveInput.factorField : PositiveSpaceTime → ℝ :=
  positiveFactorVariance (positiveSafeS (F.coefficients 0) F.s)

def PositiveInput.driftField : PositiveSpaceTime → ℝ := positiveCompletedDrift F.mu

def PositiveInput.correlationField : PositiveSpaceTime → ℝ := positiveCompletedCorrelation (F.coefficients 0)

/-- Coefficients on the physical domain, including the actual diffusion
amplitude and original conditional denominator. No repair is visible here. -/
theorem PositiveInput.primitive_original_fields (C : PrimitiveCommon F μ I q)
    (t : ℝ) (ht : t ∈ Icc 0 A.T) (x y : ℝ) (hy : 0 < y) :
    F.priceField μ I C (t,(x,y)) = A.a (t,x)*F.v (t,y)/F.originalMoment μ I C (t,x) ∧
    Real.sqrt (F.factorField (t,(x,y))) = F.s (t,y)*Real.sqrt y ∧
    F.driftField (t,(x,y)) = F.mu (t,y) ∧ F.correlationField (t,(x,y)) = F.rho (t,(x,y)) := by
  refine ⟨F.primitive_price_variance_original μ I C t ht x y hy,?_,?_,?_⟩
  · unfold PositiveInput.factorField
    rw [positive_factor_variance_sqrt _ t x y hy (positive_safe_s_pos (F.coefficients 0) F.s F.s_pos t y hy)]
    have htc : t ∈ Icc 0 (F.coefficients 0).T := ht
    simp only [positiveSafeS, if_pos htc]
  · simp [PositiveInput.driftField,positiveCompletedDrift,repairFactor_eq y hy]
  · simp [PositiveInput.correlationField,positiveCompletedCorrelation,ht,repairFactor_eq y hy,
      PositiveInput.coefficients,PositiveInput.logRho,Real.exp_log hy]

/-- Actual initial law (no truncation and no independence requirement). -/
theorem PositiveInput.primitive_initial (C : PrimitiveCommon F μ I q) :
    C.physicalLaw.map (fun u => u ⟨0,le_rfl,A.T_pos.le⟩) = μ := by
  apply C.physical_initial μ
  exact (initial_log_approximation μ I.factor_pos).physical_limit

/-- All-time calibration on the same law, including zero and T. -/
theorem PositiveInput.primitive_calibration (C : PrimitiveCommon F μ I q)
    (t : Icc (0 : ℝ) A.T) :
    (planarPathMarginal A.T A.T_pos.le C.physicalLaw t).map Prod.fst = q t :=
  C.physical_price_marginal t

/-- Integrability and constant mean are supplied by the scalar witness
of J; no Novikov assumption is used. -/
theorem PositiveInput.primitive_price_martingale (C : PrimitiveCommon F μ I q)
    (hq : ∀ t, Integrable Real.exp (q t : Measure ℝ) ∧
      (∫ x,Real.exp x ∂(q t : Measure ℝ)) = ∫ z,Real.exp z.1 ∂(μ : Measure (ℝ×ℝ))) :
    Martingale (fun t (u : PositivePath A.T) => Real.exp (u t).1)
      (completedNatural A.T C.physicalLaw) (C.physicalLaw : Measure (PositivePath A.T)) := by
  let d := F.coefficients 0
  letI : Fact ((0 : ℝ) ≤ d.T) := ⟨A.T_pos.le⟩
  obtain ⟨hD,hC⟩ := F.primitive_physical_budgets μ I C
  exact positive_price_martingale_of_marginals d A.T_pos (F.targetField μ I C) C.physicalLaw q
    (∫ z,Real.exp z.1 ∂(μ : Measure (ℝ×ℝ))) C.physical_price_marginal
    (fun t => (hq t).1) (fun t => (hq t).2) hD hC (F.primitive_compact_problem μ I C) (fun _ => rfl)

/-- The Brownian motions and continuous local Ito integrals are reconstructed
on the common physical path law. The representatives are completed only
outside the physical domain; primitive_original_fields identifies them. -/
theorem PositiveInput.primitive_brownian_reconstruction (C : PrimitiveCommon F μ I q) :
    let d := F.coefficients 0
    let Q := (C.physicalLaw : Measure (PositivePath A.T))
    let ℱ := completedNatural A.T C.physicalLaw
    let a := F.priceField μ I C
    let b := F.factorField
    let m := F.driftField
    let r := F.correlationField
    ∃ W B U V : PositivePath A.T → C(Icc (0 : ℝ) A.T, ℝ),
      FiniteHorizonBrownian A.T A.T_pos.le Q ℱ (fun t u => W u t) ∧
      FiniteHorizonBrownian A.T A.T_pos.le Q ℱ (fun t u => B u t) ∧
      Martingale (fun t u => W u t*B u t-d.bracketDensityPrimitive
        (d.progressiveRealExtension A.T_pos.le (fun t u => r (t.1,u t))) t u) ℱ Q ∧
      d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le Q ℱ (fun t u => W u t)
        (d.progressiveRealExtension A.T_pos.le (fun t u => Real.sqrt (a (t.1,u t)))) U ∧
      d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le Q ℱ (fun t u => B u t)
        (d.progressiveRealExtension A.T_pos.le (fun t u => Real.sqrt (b (t.1,u t)))) V ∧
      (∀ᵐ u ∂Q, ∀ t : Icc (0 : ℝ) A.T, 0 < (u t).2 ∧
        (u t).1 = (u ⟨0,le_rfl,A.T_pos.le⟩).1 - planarPathCoefficientIntegral a A.T A.T_pos.le t u/2 + U u t ∧
        (u t).2 = (u ⟨0,le_rfl,A.T_pos.le⟩).2 + planarPathCoefficientIntegral m A.T A.T_pos.le t u + V u t) := by
  intro d Q ℱ a b m r
  letI : Fact ((0 : ℝ) ≤ d.T) := ⟨A.T_pos.le⟩
  have hM := positive_model_moment_measurable d C.density C.measurable
  have ha : Measurable a := positive_price_variance_measurable d _ hM
  have hb : Measurable b := positive_factor_variance_measurable _ (positive_safe_s_measurable d F.s F.s_measurable)
  have hm : Measurable m := positive_completed_drift_measurable F.mu F.mu_measurable
  have hr : Measurable r := positive_completed_correlation_measurable d
  have hapos : ∀ w, 0 < a w := positive_price_variance_pos d _ (positive_model_moment_pos d C.density)
  have hbpos : ∀ w, 0 < b w := positive_factor_variance_pos _ (positive_safe_s_pos d F.s F.s_pos)
  have hrbound (w : PositiveSpaceTime) : |r w| ≤ 1 :=
    (positive_completed_correlation_bound d w).trans P.rhoStar_lt_one.le
  obtain ⟨hD,hC⟩ := F.primitive_physical_budgets μ I C
  exact positive_sde_from_compact_problem d A.T_pos a b m r ha hb hm hr hapos hbpos hrbound
    C.physicalLaw hD hC (F.primitive_compact_problem μ I C) C.physical_positive

/-- On one event, all time points have the original price, factor and
correlation coefficients. This supplies the equality of representatives
needed for the terminal theorem, independently of conditional versions
chosen on null fibres. -/
theorem PositiveInput.primitive_path_coefficients (C : PrimitiveCommon F μ I q) :
    ∀ᵐ u ∂(C.physicalLaw : Measure (PositivePath A.T)), ∀ t : Icc (0 : ℝ) A.T,
      0 < (u t).2 ∧
      F.priceField μ I C (t.1,u t) = A.a (t.1,(u t).1)*F.v (t.1,(u t).2)/F.originalMoment μ I C (t.1,(u t).1) ∧
      Real.sqrt (F.factorField (t.1,u t)) = F.s (t.1,(u t).2)*Real.sqrt (u t).2 ∧
      F.driftField (t.1,u t) = F.mu (t.1,(u t).2) ∧
      F.correlationField (t.1,u t) = F.rho (t.1,u t) := by
  filter_upwards [C.physical_positive] with u hu
  intro t
  exact ⟨hu t,F.primitive_original_fields μ I C t.1 t.property (u t).1 (u t).2 (hu t)⟩

/-- Ordinary time integrals and the correlation compensator use the exact
physical coefficients on a single full-measure set of paths. -/
theorem PositiveInput.primitive_original_time_integrals (C : PrimitiveCommon F μ I q) :
    let d := F.coefficients 0
    let Z := fun (s : ℝ) (u : PositivePath A.T) => u (scalarTimeClamp A.T A.T_pos.le s)
    ∀ᵐ u ∂(C.physicalLaw : Measure (PositivePath A.T)), ∀ t : Icc (0 : ℝ) A.T,
      planarPathCoefficientIntegral (F.priceField μ I C) A.T A.T_pos.le t u =
        (∫ s in Ioc 0 t.1, A.a (s,(Z s u).1)*F.v (s,(Z s u).2)/F.originalMoment μ I C (s,(Z s u).1)) ∧
      planarPathCoefficientIntegral F.driftField A.T A.T_pos.le t u =
        (∫ s in Ioc 0 t.1, F.mu (s,(Z s u).2)) ∧
      d.bracketDensityPrimitive (d.progressiveRealExtension A.T_pos.le
        (fun t u => F.correlationField (t.1,u t))) t u =
        (∫ s in Ioc 0 t.1, F.rho (s,Z s u)) := by
  intro d Z
  filter_upwards [C.physical_positive] with u hu
  intro t
  constructor
  · unfold planarPathCoefficientIntegral
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact (F.primitive_original_fields μ I C s ⟨hs.1.le,hs.2.trans t.2.2⟩
      (Z s u).1 (Z s u).2 (hu _)).1
  constructor
  · unfold planarPathCoefficientIntegral
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact (F.primitive_original_fields μ I C s ⟨hs.1.le,hs.2.trans t.2.2⟩
      (Z s u).1 (Z s u).2 (hu _)).2.2.1
  · unfold bracketDensityPrimitive progressiveRealExtension
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have ht : s ∈ Icc 0 A.T := ⟨hs.1.le,hs.2.trans t.2.2⟩
    change F.correlationField ((scalarTimeClamp A.T A.T_pos.le s).1, Z s u) = F.rho (s, Z s u)
    rw [scalarTimeClamp_value A.T A.T_pos.le s ht]
    exact (F.primitive_original_fields μ I C s ht (Z s u).1 (Z s u).2 (hu _)).2.2.2

end
end LSV.PositiveFactor.Scaffold
