import DufetelleMath.MathematicalFinance.PeriodicFibreProjection
import DufetelleMath.MathematicalFinance.TangentCoefficientOperators

/-! The projected tangent form depends only on the scalar price marginal. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev E := PeriodicRectangleL2 1 1
private abbrev H := periodicSobolevH1 1 1
private abbrev V := H →L[ℝ] ℝ
private abbrev Coefficients := Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ
private abbrev ν := (cellMeasure 1).prod (cellMeasure 1)

local instance tangentMarginalUnitCellProbability : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩

private theorem tangentProjectedForm_apply (c : Coefficients) (u v : H) :
    periodicSobolevFibreDualProjection (tangentSpatialOperatorFromCoefficients c u) v =
      ⟪Analysis.l2FibreProjection (tangentCurrentsFromCoefficients c u).1, v.val.2.1⟫_ℝ := by
  let X := tangentCurrentsFromCoefficients c u
  let P := periodicSobolevFibreProjection
  change periodicCurrentsNegativeDivergence 1 1 (X.1, X.2) (P v) = _
  simp only [periodicCurrentsNegativeDivergence_apply, P, periodicSobolevFibreProjection_val, inner_zero_right, add_zero]
  exact (Analysis.inner_l2FibreProjection_eq_inner X.1 v.val.2.1).symm

/-- The factor-marginal current of a projected smooth perturbation coincides
with that of the original perturbation. -/
theorem tangentPriceCurrent_marginal_fibreAverage (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (u : smoothPeriodicFunctions 1 1) :
    marginal 1 (tangentPriceCurrent d (periodicSmoothFibreAverage u).val) =
      marginal 1 (tangentPriceCurrent d u.val) := by
  let g := periodicSmoothFibreAverage u
  have pU : PeriodicXY u.val d.Lx d.Ly := by rw [hx,hy]; exact u.prop.2
  have pG : PeriodicXY g.val d.Lx d.Ly := by rw [hx,hy]; exact g.prop.2
  have hU := tangentPriceCurrent_marginal d u.val u.prop.1 pU
  have hG := tangentPriceCurrent_marginal d g.val g.prop.1 pG
  rw [hy] at hU hG
  change marginal 1 (tangentPriceCurrent d g.val) = _
  rw [hG, hU, show marginal 1 g.val = marginal 1 u.val from periodicSmoothFibreAverage_marginal u]

/-- On H¹, the projected weak tangent generator only uses the fibre
projection of its input. The identity extends from the dense smooth core. -/
theorem tangentSpatialOperator_comp_fibreProjection (c : Coefficients) (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1)
    (hc : ∀ i z, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → c i z = tangentCurrentCoefficientVector d z i) :
    periodicSobolevFibreDualProjection.comp (tangentSpatialOperatorFromCoefficients c) =
      (periodicSobolevFibreDualProjection.comp (tangentSpatialOperatorFromCoefficients c)).comp
        periodicSobolevFibreProjection := by
  let j := smoothPeriodicSobolevLinearJet 1 1
  let A := periodicSobolevFibreDualProjection.comp (tangentSpatialOperatorFromCoefficients c)
  let B := A.comp periodicSobolevFibreProjection
  change A = B
  apply ContinuousLinearMap.ext
  have eq : (fun u : H => A u) = fun u => B u := by
    apply (denseRange_smoothPeriodicSobolevLinearJet 1 1).equalizer A.continuous B.continuous
    funext u
    let g := periodicSmoothFibreAverage u
    change A (j u) = A (periodicSobolevFibreProjection (j u))
    rw [periodicSobolevFibreProjection_on_smooth]
    have hU := (tangentCurrentsFromCoefficients_on_smooth c d hx hy hc u.val u.prop.1 u.prop.2).1
    have hG := (tangentCurrentsFromCoefficients_on_smooth c d hx hy hc g.val g.prop.1 g.prop.2).1
    have e : Analysis.l2FibreProjection (tangentCurrentsFromCoefficients c (j u)).1 =
        Analysis.l2FibreProjection (tangentCurrentsFromCoefficients c (j g)).1 := by
      apply Lp.ext
      have eU := periodicRectangleFibreProjection_coe_of_ae hU
      have eG := periodicRectangleFibreProjection_coe_of_ae hG
      rw [show marginal 1 (tangentPriceCurrent d g.val) = marginal 1 (tangentPriceCurrent d u.val) from
        tangentPriceCurrent_marginal_fibreAverage d hx hy u] at eG
      exact eU.trans eG.symm
    apply ContinuousLinearMap.ext
    intro v
    change periodicSobolevFibreDualProjection (tangentSpatialOperatorFromCoefficients c (j u)) v =
      periodicSobolevFibreDualProjection (tangentSpatialOperatorFromCoefficients c (j g)) v
    rw [tangentProjectedForm_apply, tangentProjectedForm_apply, e]
  exact congrFun eq

end
end DufetelleMath.MathematicalFinance
