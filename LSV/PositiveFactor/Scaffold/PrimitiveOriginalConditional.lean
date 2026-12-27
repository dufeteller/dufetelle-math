/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveApproximationMartingale

/-! undo the time-only normalization without assuming a uniform
bound on exp(c0 t). All conditional assertions concern a.e. time; scalar
calibration concerns every time. -/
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

def PositiveInput.originalMoment (C : PrimitiveCommon F μ I q) (tx : ℝ × ℝ) : ℝ :=
  Real.exp (F.c0 tx.1)*positiveModelMoment (F.coefficients 0) C.density tx

theorem PositiveInput.originalMoment_measurable (C : PrimitiveCommon F μ I q) :
    Measurable (F.originalMoment μ I C) :=
  ((F.c0_measurable.comp measurable_fst).exp).mul
    (positive_model_moment_measurable (F.coefficients 0) C.density C.measurable)

theorem PositiveInput.originalMoment_pos (C : PrimitiveCommon F μ I q) (tx : ℝ × ℝ) :
    0 < F.originalMoment μ I C tx :=
  mul_pos (Real.exp_pos _) (positive_model_moment_pos (F.coefficients 0) C.density tx)

theorem PositiveInput.logV_denormalize (t : ℝ) (ht : t ∈ Icc 0 A.T) (x y : ℝ) (hy : 0 < y) :
    Real.exp (F.c0 t)*Real.exp (F.logV (t,(x,Real.log y))) = F.v (t,y) := by
  unfold PositiveInput.logV
  rw [Real.exp_log hy, Real.exp_log (F.normalizedV_pos t ht y hy)]
  unfold PositiveInput.normalizedV
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

/-- Deterministic scaling at each good time, then congruence of the
conditional expectation on the same physical path law. -/
theorem PositiveInput.primitive_original_conditional (C : PrimitiveCommon F μ I q) :
    let Q := (C.physicalLaw : Measure (PositivePath A.T))
    let Z := fun (t : ℝ) (u : PositivePath A.T) => u (scalarTimeClamp A.T A.T_pos.le t)
    let M := F.originalMoment μ I C
    ∀ᵐ t ∂compactTimeMeasure A.T,
      Integrable (fun u => F.v (t,(Z t u).2)) Q ∧
      Integrable (fun u => M (t,(Z t u).1)) Q ∧
      (fun u => M (t,(Z t u).1)) =ᵐ[Q]
        Q[(fun u => F.v (t,(Z t u).2)) | MeasurableSpace.comap (fun u => (Z t u).1) inferInstance] := by
  intro Q Z M
  have h := F.primitive_normalized_conditional μ I C
  have htime : ∀ᵐ t ∂compactTimeMeasure A.T, t ∈ Icc 0 A.T := ae_restrict_mem measurableSet_Icc
  filter_upwards [h,htime] with t ht htT
  let V := fun u : PositivePath A.T => Real.exp (F.logV (t,((Z t u).1,Real.log (Z t u).2)))
  let N := fun u : PositivePath A.T => (F.coefficients 0).wholeSpaceConditionalMoment C.density (t,(Z t u).1)
  let m := MeasurableSpace.comap (fun u : PositivePath A.T => (Z t u).1) inferInstance
  have hs := @positive_conditional_scaling (PositivePath A.T) ContinuousMap.measurableSpace
    Q m (Real.exp (F.c0 t)) V N ht.1 ht.2.1 ht.2.2
  have he : (fun u => Real.exp (F.c0 t)*V u) =ᵐ[Q] (fun u => F.v (t,(Z t u).2)) := by
    filter_upwards [C.physical_positive] with u hu
    exact F.logV_denormalize t htT _ _ (hu _)
  exact ⟨hs.1.congr he,hs.2.1,hs.2.2.trans (condExp_congr_ae (m := m) (μ := Q) he)⟩

/-- The actual price variance is a*v/M_original on the physical domain,
not a ratio with an epsilon floor or the auxiliary normalized numerator. -/
theorem PositiveInput.primitive_price_variance_original (C : PrimitiveCommon F μ I q)
    (t : ℝ) (ht : t ∈ Icc 0 A.T) (x y : ℝ) (hy : 0 < y) :
    positivePriceVariance (F.coefficients 0) (positiveModelMoment (F.coefficients 0) C.density) (t,(x,y)) =
      A.a (t,x)*F.v (t,y)/F.originalMoment μ I C (t,x) := by
  rw [positive_price_variance_actual _ _ t x y ht hy]
  change A.a (t,x)*Real.exp (F.logV (t,(x,Real.log y)))/positiveModelMoment (F.coefficients 0) C.density (t,x) = _
  rw [← F.logV_denormalize t ht x y hy]
  unfold PositiveInput.originalMoment
  field_simp [(Real.exp_pos (F.c0 t)).ne',(positive_model_moment_pos (F.coefficients 0) C.density (t,x)).ne'] <;> ring

/-- Explicit comparison with the conditional expectation itself on good
slices. Positivity of its representative follows from originalMoment_pos. -/
theorem PositiveInput.primitive_exact_quotient (C : PrimitiveCommon F μ I q) :
    let Q := (C.physicalLaw : Measure (PositivePath A.T))
    let Z := fun (t : ℝ) (u : PositivePath A.T) => u (scalarTimeClamp A.T A.T_pos.le t)
    ∀ᵐ t ∂compactTimeMeasure A.T, ∀ᵐ u ∂Q,
      (F.targetField μ I C).covariance 0 (t,Z t u) =
        A.a (t,(Z t u).1)*F.v (t,(Z t u).2)/
          (Q[(fun u => F.v (t,(Z t u).2)) | MeasurableSpace.comap (fun u => (Z t u).1) inferInstance]) u := by
  intro Q Z
  have h := F.primitive_original_conditional μ I C
  have htime : ∀ᵐ t ∂compactTimeMeasure A.T, t ∈ Icc 0 A.T := ae_restrict_mem measurableSet_Icc
  filter_upwards [h,htime] with t ht htT
  filter_upwards [ht.2.2,C.physical_positive] with u hu hy
  change positivePriceVariance (F.coefficients 0) (positiveModelMoment (F.coefficients 0) C.density) (t,Z t u) = _
  rw [F.primitive_price_variance_original μ I C t htT _ _ (hy _),hu]

end
end LSV.PositiveFactor.Scaffold
