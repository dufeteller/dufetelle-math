/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicFibreProjection
import DufetelleMath.MathematicalFinance.PeriodicScalarPriceEnergy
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

private theorem ae_unitRectangle :
    ∀ᵐ z ∂ν, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ x ∂cellMeasure 1, x ∈ Icc (0 : ℝ) 1 := by
    simpa [cellMeasure] using
      (ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc)
  exact (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
    (h.mono fun x hx => h.mono fun y hy => ⟨hx, hy⟩)

set_option maxHeartbeats 1000000 in
/-- The projected horizontal current on all of H¹ is the scalar current
`((aℓ)ₓ + aℓ)/2`, where `ℓ` is the fibre marginal. The two coefficients
represent `a/2` and `(aₓ + a)/2` on the unit cell. -/
theorem tangentProjectedPriceCurrent_eq_scalar (c : Coefficients) (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1)
    (hc : ∀ i z, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → c i z = tangentCurrentCoefficientVector d z i)
    (principal drift : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (hp : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, principal z = d.a z.1 / 2)
    (hb : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, drift z = (deriv d.a z.1 + d.a z.1) / 2)
    (u : H) :
    Analysis.l2FibreProjection (tangentCurrentsFromCoefficients c u).1 =
      periodicScalarPriceCurrent principal drift (periodicSobolevFibreProjection u) := by
  let A : H →L[ℝ] E := Analysis.l2FibreProjection.comp
    ((ContinuousLinearMap.fst ℝ E E).comp (tangentCurrentsFromCoefficients c))
  let B := (periodicScalarPriceCurrent principal drift).comp periodicSobolevFibreProjection
  change A u = B u
  refine (denseRange_smoothPeriodicSobolevLinearJet 1 1).induction_on u
    (isClosed_eq A.continuous B.continuous) fun w => ?_
  let j := smoothPeriodicSobolevLinearJet 1 1
  let g := periodicSmoothFibreAverage w
  let ℓ := marginal 1 w.val
  change Analysis.l2FibreProjection (tangentCurrentsFromCoefficients c (j w)).1 =
    periodicScalarPriceCurrent principal drift (periodicSobolevFibreProjection (j w))
  rw [periodicSobolevFibreProjection_on_smooth]
  have currents : ((tangentCurrentsFromCoefficients c (j w)).1 : ℝ × ℝ → ℝ) =ᵐ[ν]
      tangentPriceCurrent d w.val :=
    (tangentCurrentsFromCoefficients_on_smooth c d hx hy hc w.val w.prop.1 w.prop.2).1
  have hw : PeriodicXY w.val d.Lx d.Ly := by
    rw [hx, hy]
    exact w.prop.2
  have marginalCurrent := tangentPriceCurrent_marginal d w.val w.prop.1 hw
  rw [hy] at marginalCurrent
  have hCurrent := periodicRectangleFibreProjection_coe_of_ae currents
  have hv : (j g).val.1 =ᵐ[ν] g.val :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 g.prop.1.continuous)
  have hd : (j g).val.2.1 =ᵐ[ν] partialX g.val :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 (smooth_partialX _ g.prop.1).continuous)
  let X := Analysis.lpBoundedMultiplier principal (j g).val.2.1
  let Y := Analysis.lpBoundedMultiplier drift (j g).val.1
  change Analysis.l2FibreProjection (tangentCurrentsFromCoefficients c (j w)).1 = X + Y
  apply Lp.ext
  filter_upwards [hCurrent, hv, hd, Lp.coeFn_add X Y, Analysis.lpBoundedMultiplier_coe principal (j g).val.2.1,
    Analysis.lpBoundedMultiplier_coe drift (j g).val.1, ae_unitRectangle] with z hC hV hD hAdd hX hY hz
  have hDerivative : partialX g.val z = deriv ℓ z.1 :=
    (smooth_slice_derivative_x g.val g.prop.1 z.1 z.2).deriv.symm
  have hProduct : deriv (fun x => d.a x * ℓ x) z.1 = deriv d.a z.1 * ℓ z.1 + d.a z.1 * deriv ℓ z.1 :=
    ((d.sa.differentiable (by simp) z.1).hasDerivAt.mul
      (((smooth_marginal 1 w.val w.prop.1).differentiable (by simp) z.1).hasDerivAt)).deriv
  change _ = (X + Y) z
  simp only [Pi.add_apply] at hAdd
  rw [hC, hAdd, show X z = _ from hX, show Y z = _ from hY, hV, hD, hp z hz, hb z hz,
    hDerivative, marginalCurrent]
  change (deriv (fun x => d.a x * ℓ x) z.1 + d.a z.1 * ℓ z.1) / 2 =
    d.a z.1 / 2 * deriv ℓ z.1 + (deriv d.a z.1 + d.a z.1) / 2 * ℓ z.1
  rw [hProduct]
  ring

/-- In the weak projected equation the scalar current pairs only with the
price derivative of the test. The sign corresponds to negative divergence. -/
theorem tangentProjectedForm_eq_scalar (c : Coefficients) (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1)
    (hc : ∀ i z, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → c i z = tangentCurrentCoefficientVector d z i)
    (principal drift : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (hp : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, principal z = d.a z.1 / 2)
    (hb : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, drift z = (deriv d.a z.1 + d.a z.1) / 2)
    (u v : H) :
    periodicSobolevFibreDualProjection (tangentSpatialOperatorFromCoefficients c u) v =
      ⟪periodicScalarPriceCurrent principal drift (periodicSobolevFibreProjection u), v.val.2.1⟫_ℝ := by
  rw [tangentProjectedForm_apply, tangentProjectedPriceCurrent_eq_scalar c d hx hy hc principal drift hp hb]

private def boundedPriceCoefficient (a : C(ℝ, ℝ)) : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  let clamp : C(ℝ × ℝ, ↥(Icc (0 : ℝ) 1)) :=
    ⟨fun z => ⟨max 0 (min z.1 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
      (continuous_const.max (continuous_fst.min continuous_const)).subtype_mk _⟩
  let restriction : C(↥(Icc (0 : ℝ) 1), ℝ) := a.comp ⟨Subtype.val, continuous_subtype_val⟩
  let _ : CompactSpace (↥(Icc (0 : ℝ) 1)) := isCompact_iff_compactSpace.mp isCompact_Icc
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ clamp
    (ContinuousMap.linearIsometryBoundedOfCompact (↥(Icc (0 : ℝ) 1)) ℝ ℝ restriction)

private theorem boundedPriceCoefficient_eq (a : C(ℝ, ℝ)) (z : ℝ × ℝ)
    (hz : z.1 ∈ Icc (0 : ℝ) 1) : boundedPriceCoefficient a z = a z.1 := by
  change a (max 0 (min z.1 1)) = a z.1
  rw [min_eq_left hz.2, max_eq_right hz.1]

/-- The two coefficients of the exact scalar price current, extended
constantly beyond the endpoints of the unit price cell. -/
def tangentScalarPriceCoefficients (d : TorusLSVData) :
    BoundedContinuousFunction (ℝ × ℝ) ℝ × BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  (boundedPriceCoefficient ⟨fun x => d.a x / 2, d.sa.continuous.div_const _⟩,
    boundedPriceCoefficient ⟨fun x => (deriv d.a x + d.a x) / 2,
      ((d.sa.continuous_deriv (by simp)).add d.sa.continuous).div_const _⟩)

/-- The coefficient extension agrees with the physical coefficients on
the price cell. -/
theorem tangentScalarPriceCoefficients_apply (d : TorusLSVData) (z : ℝ × ℝ)
    (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    (tangentScalarPriceCoefficients d).1 z = d.a z.1 / 2 ∧
      (tangentScalarPriceCoefficients d).2 z = (deriv d.a z.1 + d.a z.1) / 2 :=
  ⟨boundedPriceCoefficient_eq _ z hz, boundedPriceCoefficient_eq _ z hz⟩

/-- Scalar ellipticity and lower-order bounds transfer to the Bochner
representatives on the spatial cell. -/
theorem tangentScalarPriceCoefficients_bounds (d : TorusLSVData) {m K : ℝ}
    (hm : ∀ x ∈ Icc (0 : ℝ) 1, m ≤ d.a x / 2)
    (hK : ∀ x ∈ Icc (0 : ℝ) 1, |(deriv d.a x + d.a x) / 2| ≤ K) :
    (∀ᵐ z ∂ν, m ≤ (tangentScalarPriceCoefficients d).1 z) ∧
      ∀ᵐ z ∂ν, |(tangentScalarPriceCoefficients d).2 z| ≤ K := by
  constructor
  · filter_upwards [ae_unitRectangle] with z hz
    rw [(tangentScalarPriceCoefficients_apply d z hz.1).1]
    exact hm z.1 hz.1
  · filter_upwards [ae_unitRectangle] with z hz
    rw [(tangentScalarPriceCoefficients_apply d z hz.1).2]
    exact hK z.1 hz.1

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
