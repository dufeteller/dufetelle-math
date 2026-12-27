/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitivePhysicalFluxes
import LSV.PositiveFactor.Scaffold.PhysicalSDEAssembly

/-! integrability and target generator on the physical law. This
module does not yet assert the martingale identities on the approximants. -/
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

def PositiveInput.targetField (C : PrimitiveCommon F μ I q) : PlanarCoefficientField :=
  positiveModelField (F.coefficients 0) C.density C.measurable F.mu F.s F.mu_measurable F.s_measurable

theorem PositiveInput.targetField_pullback (C : PrimitiveCommon F μ I q)
    (w : PositiveSpaceTime) (ht : w.1 ∈ Icc 0 A.T) :
    let c := F.targetField μ I C
    c.drift 0 (spaceTimeExp w) = -F.targetPrice C.density w/2 ∧
      c.drift 1 (spaceTimeExp w) = F.physicalDriftOnLog w ∧
      c.covariance 0 (spaceTimeExp w) = F.targetPrice C.density w ∧
      c.covariance 1 (spaceTimeExp w) = F.logRho w*Real.sqrt (F.targetPrice C.density w)*Real.sqrt (F.targetFactor w) ∧
      c.covariance 2 (spaceTimeExp w) = F.targetFactor w :=
  positive_model_field_pullback (F.coefficients 0) C.density C.measurable F.mu F.s F.mu_measurable F.s_measurable w ht

/-- The four limiting products yield precisely the integrability required
by canonical_covariance_certificate, on the pushforward of C.pathLaw. -/
theorem PositiveInput.primitive_physical_budgets (C : PrimitiveCommon F μ I q) :
    let c := F.targetField μ I C
    (∀ i, Integrable (c.drift i) (occupation A.T A.T_pos.le C.physicalLaw)) ∧
      (∀ i, Integrable (c.covariance i) (occupation A.T A.T_pos.le C.physicalLaw)) := by
  intro c
  have hA := (F.primitive_price_flux μ I C).integrable
  have hB := (F.primitive_factor_flux μ I C).integrable
  have hb := (F.primitive_drift_flux μ I C).integrable
  have hM := (F.primitive_mixed_flux μ I C).integrable
  have h0 := positive_cylinder_time A.T
  constructor
  · intro i
    apply C.physical_integrable_of_log_weighted _ (c.drift_measurable i)
    fin_cases i
    · have h := hA.const_mul (-1/2)
      apply h.congr
      filter_upwards [h0] with w hw
      calc
        _ = (-F.targetPrice C.density w / 2) * C.density w := by ring
        _ = _ := congrArg (fun x => x * C.density w) (F.targetField_pullback μ I C w hw).1.symm
    · apply hb.congr
      filter_upwards [h0] with w hw
      exact congrArg (fun x => x * C.density w) (F.targetField_pullback μ I C w hw).2.1.symm
  · intro i
    apply C.physical_integrable_of_log_weighted _ (c.covariance_measurable i)
    fin_cases i
    · apply hA.congr
      filter_upwards [h0] with w hw
      exact congrArg (fun x => x * C.density w) (F.targetField_pullback μ I C w hw).2.2.1.symm
    · apply hM.congr
      filter_upwards [h0] with w hw
      exact congrArg (fun x => x * C.density w) (F.targetField_pullback μ I C w hw).2.2.2.1.symm
    · apply hB.congr
      filter_upwards [h0] with w hw
      exact congrArg (fun x => x * C.density w) (F.targetField_pullback μ I C w hw).2.2.2.2.symm

/-- Identify the actual target generator, rather than a separate limit
chosen from the martingale tests. -/
theorem PositiveInput.primitive_target_generator (C : PrimitiveCommon F μ I q)
    (φ : ℝ × ℝ → ℝ) (w : PositiveSpaceTime) (ht : w.1 ∈ Icc 0 A.T) :
    (F.targetField μ I C).generator φ (spaceTimeExp w) =
      positiveGenerator (F.targetPrice C.density) F.targetFactor
        (fun w => F.logRho w*Real.sqrt (F.targetPrice C.density w)*Real.sqrt (F.targetFactor w))
        F.physicalDriftOnLog φ w := by
  obtain ⟨hd0,hd1,hc0,hc1,hc2⟩ := F.targetField_pullback μ I C w ht
  rw [PlanarCoefficientField.generator_formula,hd0,hd1,hc0,hc1,hc2]
  unfold positiveGenerator spaceTimeExp
  ring

theorem PositiveInput.primitive_target_generator_flux (C : PrimitiveCommon F μ I q)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    FluxConvergesL1 A.T (fun n w => positiveGenerator (F.outerPrice μ I (C.index n))
      (F.outerFactor (C.index n)) (fun w => F.logRho w*Real.sqrt (F.outerPrice μ I (C.index n) w)*
        Real.sqrt (F.outerFactor (C.index n) w)) F.physicalDriftOnLog φ w*
        F.outerDensity μ I (C.index n) w)
      (fun w => (F.targetField μ I C).generator φ (spaceTimeExp w)*C.density w) := by
  apply positive_flux_congr (F.primitive_generator_flux μ I C φ hφ hc)
  · filter_upwards [positive_cylinder_time A.T] with w hw
    rw [F.primitive_target_generator μ I C φ w hw]
  · exact fun _ => Filter.EventuallyEq.rfl

/-- The exact normalized conditional expectation holds for a.e. time on
this physical path law. The every-time scalar marginal is C.calibrated;
these are different assertions and neither is replaced by the other. -/
theorem PositiveInput.primitive_normalized_conditional (C : PrimitiveCommon F μ I q) :
    let Q := (C.physicalLaw : Measure (PositivePath A.T))
    let Z := fun (t : ℝ) (u : PositivePath A.T) => u (scalarTimeClamp A.T A.T_pos.le t)
    let V := fun (t : ℝ) (u : PositivePath A.T) => Real.exp (F.logV (t,((Z t u).1,Real.log (Z t u).2)))
    let M := (F.coefficients 0).wholeSpaceConditionalMoment C.density
    ∀ᵐ t ∂compactTimeMeasure A.T,
      Integrable (V t) Q ∧ Integrable (fun u => M (t,(Z t u).1)) Q ∧
      (fun u => M (t,(Z t u).1)) =ᵐ[Q]
        Q[V t | MeasurableSpace.comap (fun u => (Z t u).1) inferInstance] :=
  positive_conditional_slices C (F.coefficients 0) (F.primitive_variance_flux μ I C).integrable

end
end LSV.PositiveFactor.Scaffold
