/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpOperatorFamily
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Supremum norm control of multiplication on scalar Bochner spaces. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace DufetelleMath.Analysis

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def scalarMultiplier (a : ℝ) : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ

private theorem continuous_scalarMultiplier : Continuous scalarMultiplier :=
  continuous_id.smul continuous_const

private theorem norm_scalarMultiplier (a : ℝ) : ‖scalarMultiplier a‖ = ‖a‖ := by
  simp only [scalarMultiplier, norm_smul, ContinuousLinearMap.norm_id, mul_one]

/-- A bounded continuous real coefficient acts by pointwise multiplication. -/
noncomputable def lpBoundedMultiplier (a : BoundedContinuousFunction X ℝ) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  lpOperatorFamily (fun x => scalarMultiplier (a x))
    (continuous_scalarMultiplier.comp a.continuous).aestronglyMeasurable ‖a‖₊
    (ae_of_all _ fun x => (norm_scalarMultiplier (a x)).trans_le (a.norm_coe_le_norm x))

/-- The operator acts by the given real coefficient almost everywhere. -/
theorem lpBoundedMultiplier_coe (a : BoundedContinuousFunction X ℝ) (u : Lp ℝ p μ) :
    lpBoundedMultiplier a u =ᵐ[μ] fun x => a x * u x := by
  exact lpOperatorFamily_coe (fun x => scalarMultiplier (a x))
    (continuous_scalarMultiplier.comp a.continuous).aestronglyMeasurable ‖a‖₊
    (ae_of_all _ fun x => (norm_scalarMultiplier (a x)).trans_le (a.norm_coe_le_norm x)) u

/-- Uniform smallness of the difference of two coefficients controls the
operator norm difference of their multiplication operators. -/
theorem norm_lpBoundedMultiplier_sub_le (a b : BoundedContinuousFunction X ℝ) :
    ‖(lpBoundedMultiplier (μ := μ) (p := p) a : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) - lpBoundedMultiplier b‖ ≤ ‖a - b‖ := by
  have h (x : X) : ‖scalarMultiplier (a x) - scalarMultiplier (b x)‖ ≤ ‖a - b‖ := by
    have eq : scalarMultiplier (a x) - scalarMultiplier (b x) = scalarMultiplier (a x - b x) := by
      apply ContinuousLinearMap.ext
      intro y
      change a x * y - b x * y = (a x - b x) * y
      exact (sub_mul _ _ _).symm
    rw [eq]
    exact (norm_scalarMultiplier (a x - b x)).trans_le ((a - b).norm_coe_le_norm x)
  exact norm_lpOperatorFamily_sub_le _ _ (continuous_scalarMultiplier.comp a.continuous).aestronglyMeasurable
    (continuous_scalarMultiplier.comp b.continuous).aestronglyMeasurable ‖a‖₊ ‖b‖₊ ‖a - b‖₊
    (ae_of_all _ fun x => (norm_scalarMultiplier (a x)).trans_le (a.norm_coe_le_norm x))
    (ae_of_all _ fun x => (norm_scalarMultiplier (b x)).trans_le (b.norm_coe_le_norm x)) (ae_of_all _ h)

/-- Continuous dependence in the uniform norm transfers to multiplication
in the operator norm. -/
theorem lipschitz_lpBoundedMultiplier : LipschitzWith 1 (lpBoundedMultiplier (μ := μ) (p := p)) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    have bound : ‖a - b‖ ≤ dist a b := (BoundedContinuousFunction.norm_le dist_nonneg).2 (fun x => by
      change ‖a x - b x‖ ≤ dist a b
      exact (dist_eq_norm _ _).symm.trans_le (BoundedContinuousFunction.dist_coe_le_dist x))
    rw [NNReal.coe_one, one_mul, dist_eq_norm (lpBoundedMultiplier (μ := μ) (p := p) a)]
    exact (norm_lpBoundedMultiplier_sub_le (μ := μ) (p := p) a b).trans bound

end DufetelleMath.Analysis
