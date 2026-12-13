import DufetelleMath.MathematicalFinance.PeriodicCoefficientLipschitz
import DufetelleMath.MathematicalFinance.TangentCoefficientOperators

/-! Sensitivity of the periodic weak form under spatial coefficient shifts. -/

open LSV LSV.CommonMarginal
open scoped NNReal BoundedContinuousFunction

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H := ↥(periodicSobolevH1 1 1)

noncomputable local instance : NormedAddCommGroup (H →L[ℝ] periodicSobolevHminusOne 1 1) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ H (H →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance

/-- The weak generator built from translated Lipschitz coefficients has
an increment proportional to the physical shift in the original energy norms. -/
theorem norm_tangentSpatialOperatorFromCoefficients_translate_sub_le
    (a : Fin 9 → (ℝ × ℝ) →ᵇ ℝ) (c : ℝ × ℝ) (B : ℝ≥0) (C : ℝ)
    (ha : ∀ i, ‖a i‖ ≤ C) (hLip : ∀ i, LipschitzWith B (a i)) :
    ‖tangentSpatialOperatorFromCoefficients (fun i => periodicCoefficientTranslate c (a i)) -
      tangentSpatialOperatorFromCoefficients a‖ ≤
      2 * ((3 + 6 * C) * (B * ‖c‖)) := by
  have hC := (norm_nonneg (a 0)).trans (ha 0)
  refine norm_tangentSpatialOperatorFromCoefficients_sub_le _ _ ?_ ha ?_
  · intro i
    apply (BoundedContinuousFunction.norm_le hC).mpr
    intro z
    rw [periodicCoefficientTranslate_apply]
    exact ((a i).norm_coe_le_norm _).trans (ha i)
  · exact fun i => norm_periodicCoefficientTranslate_sub_le c (a i) (hLip i)

end
end DufetelleMath.MathematicalFinance
