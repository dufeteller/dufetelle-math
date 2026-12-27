/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentCoefficientOperators
import DufetelleMath.MathematicalFinance.PeriodicFibreProjection
import DufetelleMath.MathematicalFinance.TangentEnergyEstimate

/-! Explicit bounds on the principal fibre-centred current. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev E := PeriodicRectangleL2 1 1
private abbrev ν := (cellMeasure 1).prod (cellMeasure 1)
private abbrev Coefficient := BoundedContinuousFunction (ℝ × ℝ) ℝ
local instance : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩

private abbrev mult (a : Coefficient) : E →L[ℝ] E := Analysis.lpBoundedMultiplier a
private abbrev average : E →L[ℝ] E := Analysis.l2FibreProjection

private theorem norm_mult_apply_le (a : Coefficient) (x : E) : ‖mult a x‖ ≤ ‖a‖ * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Analysis.lpBoundedMultiplier_coe a x] with z hz
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm z) (norm_nonneg _)

/-- The order-one current from the two input gradients alone.
The horizontal gradient is centred by the weighted fibre average. -/
def periodicPrincipalFibreFlux (a π m C Ehalf : Coefficient) : E × E →L[ℝ] E × E :=
  let X := ContinuousLinearMap.fst ℝ E E
  let Y := ContinuousLinearMap.snd ℝ E E
  let centered := X - (mult π).comp (average.comp ((mult m).comp X))
  ((mult a).comp centered + (mult C).comp Y).prod ((mult Ehalf).comp Y)

/-- The principal current bound `P₀` of Appendix A for the maximum norm
on the pair of derivative classes. -/
theorem norm_periodicPrincipalFibreFlux_le (a π m C Ehalf : Coefficient) :
    ‖periodicPrincipalFibreFlux a π m C Ehalf‖ ≤ ‖a‖ * (1 + ‖π‖ * ‖m‖) + ‖C‖ + ‖Ehalf‖ := by
  let P₀ := ‖a‖ * (1 + ‖π‖ * ‖m‖) + ‖C‖ + ‖Ehalf‖
  have hP₀ : 0 ≤ P₀ := by dsimp [P₀]; positivity
  refine (periodicPrincipalFibreFlux a π m C Ehalf).opNorm_le_bound hP₀ fun v => ?_
  have hmean : ‖mult π (average (mult m v.1))‖ ≤ (‖π‖ * ‖m‖) * ‖v‖ := by
    have h₁ : ‖average (mult m v.1)‖ ≤ ‖mult m v.1‖ :=
      (average.le_opNorm _).trans ((mul_le_mul_of_nonneg_right Analysis.norm_l2FibreProjection_le_one (norm_nonneg _)).trans_eq (one_mul _))
    have h₂ : ‖mult m v.1‖ ≤ ‖m‖ * ‖v‖ := (norm_mult_apply_le m v.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
    exact (norm_mult_apply_le π _).trans
      ((mul_le_mul_of_nonneg_left (h₁.trans h₂) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hcenter : ‖v.1 - mult π (average (mult m v.1))‖ ≤ (1 + ‖π‖ * ‖m‖) * ‖v‖ := by
    rw [add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_fst_le v) hmean)
  have hX : ‖mult a (v.1 - mult π (average (mult m v.1))) + mult C v.2‖ ≤
      (‖a‖ * (1 + ‖π‖ * ‖m‖) + ‖C‖) * ‖v‖ := by
    rw [add_mul, mul_assoc]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mult_apply_le a _).trans (mul_le_mul_of_nonneg_left hcenter (norm_nonneg _)))
      ((norm_mult_apply_le C _).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))))
  have hY : ‖mult Ehalf v.2‖ ≤ ‖Ehalf‖ * ‖v‖ := (norm_mult_apply_le Ehalf _).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))
  change max ‖mult a (v.1 - mult π (average (mult m v.1))) + mult C v.2‖ ‖mult Ehalf v.2‖ ≤ P₀ * ‖v‖
  exact max_le (hX.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)))
    (hY.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)))

/-- Almost-everywhere representatives of the principal current. The fibre
mean is the same normalized integral as on the smooth periodic core. -/
theorem periodicPrincipalFibreFlux_coe (a π m C Ehalf : Coefficient) (x y : E)
    {u v : ℝ × ℝ → ℝ} (hu : x =ᵐ[ν] u) (hv : y =ᵐ[ν] v) :
    ((periodicPrincipalFibreFlux a π m C Ehalf (x,y)).1 : ℝ × ℝ → ℝ) =ᵐ[ν]
      (fun z => a z * (u z - π z * marginal 1 (fun w => m w * u w) z.1) + C z * v z) ∧
    ((periodicPrincipalFibreFlux a π m C Ehalf (x,y)).2 : ℝ × ℝ → ℝ) =ᵐ[ν]
      (fun z => Ehalf z * v z) := by
  let mx := mult m x
  let M := average mx
  let πM := mult π M
  let z := x - πM
  let h := mult a z
  let c := mult C y
  have emx : mx =ᵐ[ν] fun w => m w * u w :=
    (Analysis.lpBoundedMultiplier_coe m x).trans (hu.mono fun w hw => congrArg (m w * ·) hw)
  have eM : M =ᵐ[ν] fun w => marginal 1 (fun w => m w * u w) w.1 :=
    periodicRectangleFibreProjection_coe_of_ae emx
  have eπM : πM =ᵐ[ν] fun w => π w * marginal 1 (fun w => m w * u w) w.1 :=
    (Analysis.lpBoundedMultiplier_coe π M).trans (eM.mono fun w hw => congrArg (π w * ·) hw)
  have ez := (Lp.coeFn_sub x πM).trans (hu.sub eπM)
  have eh := (Analysis.lpBoundedMultiplier_coe a z).trans (ez.mono fun w hw => congrArg (a w * ·) hw)
  have ec := (Analysis.lpBoundedMultiplier_coe C y).trans (hv.mono fun w hw => congrArg (C w * ·) hw)
  exact ⟨(Lp.coeFn_add h c).trans (eh.add ec),
    (Analysis.lpBoundedMultiplier_coe Ehalf y).trans (hv.mono fun w hw => congrArg (Ehalf w * ·) hw)⟩

private abbrev plane := ℝ × ℝ
private abbrev cell := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

private def extend (f : plane → ℝ) (hf : Continuous f) : Coefficient :=
  unitRectangleExtension ⟨fun z => f z.val, hf.comp continuous_subtype_val⟩

private theorem extend_apply (f : plane → ℝ) (hf : Continuous f) (z : plane) (hz : z ∈ cell) :
    extend f hf z = f z :=
  unitRectangleExtension_apply ⟨fun z => f z.val, hf.comp continuous_subtype_val⟩ z hz

private def halfPrice (d : TorusLSVData) : Coefficient :=
  extend (fun z => d.aw z / 2) (d.smooth_aw.continuous.div_const 2)

private def conditionalDensity (d : TorusLSVData) : Coefficient :=
  extend (fun z => d.p z / d.q z.1)
    (d.sp.continuous.div (d.smooth_q.continuous.comp continuous_fst) fun z => (d.q_pos z.1).ne')

private def normalizedFactor (d : TorusLSVData) : Coefficient := extend d.w d.smooth_w.continuous

private def mixed (d : TorusLSVData) : Coefficient :=
  extend (tangentMixedMultiplier d)
    ((d.srho.continuous.mul (Real.continuous_sqrt.comp d.smooth_aw.continuous)).mul
      (d.seta.continuous.comp continuous_snd))

private def halfFactor (d : TorusLSVData) : Coefficient :=
  extend (fun z => d.eta z.2 ^ 2 / 2) (((d.seta.continuous.comp continuous_snd).pow 2).div_const 2)

/-- The Appendix A principal current of a physical reference, acting on
arbitrary square-integrable pairs of spatial gradients. -/
def periodicPhysicalPrincipalFlux (d : TorusLSVData) : E × E →L[ℝ] E × E :=
  periodicPrincipalFibreFlux (halfPrice d) (conditionalDensity d) (normalizedFactor d) (mixed d) (halfFactor d)

/-- The explicit sum of the sup-norm products of the physical reference
coefficients on the unit cell. -/
def periodicPhysicalPrincipalFluxBound (d : TorusLSVData) : ℝ :=
  ‖halfPrice d‖ * (1 + ‖conditionalDensity d‖ * ‖normalizedFactor d‖) + ‖mixed d‖ + ‖halfFactor d‖

theorem norm_periodicPhysicalPrincipalFlux_le (d : TorusLSVData) :
    ‖periodicPhysicalPrincipalFlux d‖ ≤ periodicPhysicalPrincipalFluxBound d :=
  norm_periodicPrincipalFibreFlux_le (halfPrice d) (conditionalDensity d) (normalizedFactor d) (mixed d) (halfFactor d)

set_option maxHeartbeats 1300000 in
/-- At every smooth zero-marginal field the bounded principal operator
represents the two principal currents in the physical decomposition. -/
theorem periodicPhysicalPrincipalFlux_on_smooth_zero_marginal (d : TorusLSVData) (hy : d.Ly = 1)
    (u : plane → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1) (hzero : marginal 1 u = 0) :
    let J := smoothPeriodicSobolevTest u su pu
    let F := periodicPhysicalPrincipalFlux d (J.val.2.1, J.val.2.2)
    (F.1 : plane → ℝ) =ᵐ[ν] tangentPrincipalPriceCurrent d u ∧
      (F.2 : plane → ℝ) =ᵐ[ν] tangentPrincipalFactorCurrent d u := by
  intro J F
  have ux : J.val.2.1 =ᵐ[ν] partialX u := (continuous_memLp_periodicRectangle 1 1 (smooth_partialX _ su).continuous).coeFn_toLp
  have uy : J.val.2.2 =ᵐ[ν] partialY u := (continuous_memLp_periodicRectangle 1 1 (smooth_partialY _ su).continuous).coeFn_toLp
  have H := periodicPrincipalFibreFlux_coe (halfPrice d) (conditionalDensity d) (normalizedFactor d)
    (mixed d) (halfFactor d) J.val.2.1 J.val.2.2 ux uy
  have support : ∀ᵐ z ∂ν, z ∈ cell := by
    simpa only [show ν = rectangleMeasure 1 1 by simp [ν, cellMeasure, rectangleMeasure]] using rectangleMeasure_ae_mem 1 1
  constructor
  · refine H.1.trans ?_
    filter_upwards [support] with z hz
    have hm : marginal 1 (fun w => normalizedFactor d w * partialX u w) z.1 =
        marginal 1 (fun w => d.w w * partialX u w) z.1 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy'
      exact congrArg (· * partialX u (z.1,y)) (extend_apply d.w d.smooth_w.continuous _ ⟨hz.1,hy'⟩)
    have hp : halfPrice d z = d.aw z / 2 := extend_apply _ _ z hz
    have hπ : conditionalDensity d z = d.p z / d.q z.1 := extend_apply _ _ z hz
    have hc : mixed d z = tangentMixedMultiplier d z := extend_apply _ _ z hz
    rw [hp,hπ,hc,hm, tangent_principal_price_as_weighted d hy u su hzero z]
  · refine H.2.trans ?_
    filter_upwards [support] with z hz
    exact congrArg (· * partialY u z) (extend_apply _ _ z hz)

end
end DufetelleMath.MathematicalFinance
