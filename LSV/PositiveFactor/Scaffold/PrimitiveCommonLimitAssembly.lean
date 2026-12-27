/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveWeakDerivatives
import LSV.PositiveFactor.Scaffold.SelectedCommonLimitAssembly
import LSV.PositiveFactor.Scaffold.SelectedEnergyTransfer
import LSV.PositiveFactor.Scaffold.LimitOccupationMoments
import LSV.PositiveFactor.Scaffold.LimitSobolevEnergy

/-! primitive inputs to a common limit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {A : LocalVariance} {P : PositiveParameters}

theorem PositiveInput.primitive_common_limit
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I : PositiveInitialData P μ)
    :
    let G := F.selected μ I F.sourceDerivatives
    let Qn := fun n => positiveSelectedPathLaw (G n)
    let pn := fun n => (G n).curve.density
    ∃ Q : ProbabilityMeasure C(Icc (0 : ℝ) A.T, ℝ),
      ∃ W : Icc (0 : ℝ) A.T → C(Icc (0 : ℝ) A.T, ℝ) → ℝ,
        let q := fun t : Icc (0 : ℝ) A.T => scalarPathMarginal A.T A.T_pos.le Q t
        FiniteHorizonBrownian A.T A.T_pos.le (Q : Measure _) (scalarNaturalPathFiltration A.T) W ∧
        (F.coefficients 0).IsScalarItoSolution A.T_pos.le (Q : Measure _) (scalarNaturalPathFiltration A.T) W id ∧
        HasScalarScoreDensityCurve (scalarPathMarginal A.T A.T_pos.le Q) A.a A.T ∧
        (∀ t, Integrable Real.exp (q t : Measure ℝ) ∧
          (∫ x, Real.exp x ∂(q t : Measure ℝ)) = ∫ z,Real.exp z.1 ∂(μ : Measure (ℝ×ℝ))) ∧
        Nonempty (PositiveCommonLimit A.T A.T_pos Qn pn (logInitialLaw μ) q) := by
  obtain ⟨B,hB,hbudget⟩ := F.primitive_source_budget μ I
  exact F.selected_common_limit_of_entropy μ I F.sourceDerivatives B hB hbudget F.sourceDerivatives_price_zero

/-- Every admissible signed factor moment on the same extracted density. -/
theorem PositiveInput.primitive_limit_occupation_moment
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I : PositiveInitialData P μ) (q : Icc (0 : ℝ) A.T → ProbabilityMeasure ℝ)
    (C : PositiveCommonLimit A.T A.T_pos
      (fun n => positiveSelectedPathLaw (F.selected μ I F.sourceDerivatives n))
      (fun n => (F.selected μ I F.sourceDerivatives n).curve.density) (logInitialLaw μ) q)
    (α : ℝ) (hα : -P.nu < α) :
    Integrable (fun w => Real.exp (α*w.2.2)*C.density w) (positiveCylinder A.T) := by
  obtain ⟨B,hB,hm⟩ := F.selected_signed_moments μ I F.sourceDerivatives α hα
  apply positive_limit_exp_integrable_of_uniform C α B hB
  intro n t
  dsimp only
  let G := F.selected μ I F.sourceDerivatives n
  have he : planarPathMarginal A.T A.T_pos.le (positiveSelectedPathLaw G) t = G.curve.law t :=
    G.sde.covarianceLaw.marginals t
  rw [he]
  exact hm n t t.property

/-- Price root gradient on precisely the same extracted density. -/
theorem PositiveInput.primitive_limit_price_root
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I : PositiveInitialData P μ) (q : Icc (0 : ℝ) A.T → ProbabilityMeasure ℝ)
    (C : PositiveCommonLimit A.T A.T_pos
      (fun n => positiveSelectedPathLaw (F.selected μ I F.sourceDerivatives n))
      (fun n => (F.selected μ I F.sourceDerivatives n).curve.density) (logInitialLaw μ) q)
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T)
    (r : ℝ) (hr : 1 < r) (hrν : r < 2*P.nu/(P.nu+P.gstar)) :
    ∃ G : PositiveSpaceTime → ℝ, Measurable G ∧
      MemLp G (ENNReal.ofReal r) ((volume.restrict (Icc δ A.T)).prod volume) ∧
      (∀ᵐ t ∂volume.restrict (Icc δ A.T),
        HasWeakDirectionalDerivative (fun z => (C.density (t,z))^(1/r)) (fun z => G (t,z)) (1,0)) := by
  obtain ⟨H,hH,hbudget⟩ := F.primitive_source_budget μ I
  obtain ⟨B,hB,hD⟩ := F.selected_price_root_tail μ I F.sourceDerivatives H hH hbudget
    F.sourceDerivatives_price_zero δ hδ hδT r hr hrν
  choose D hD using hD
  obtain ⟨G,hG,hLp,_,hweak⟩ := positive_price_root_on_common_limit C δ hδ r hr
    (fun n => (F.selected μ I F.sourceDerivatives n).curve.integrable)
    (fun n => (F.selected μ I F.sourceDerivatives n).curve.nonnegative)
    (fun n => D (C.index n)) B hB (fun n => hD (C.index n))
  exact ⟨G,hG,hLp,hweak⟩

end
end LSV.PositiveFactor.Scaffold
