/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorMultiplier
import DufetelleMath.MathematicalFinance.CIRConstantMarginalGraph
import Foundations.Analysis.SharedSectionKernelTransport
import DufetelleMath.MathematicalFinance.CIRMovingGammaTests

/-! The original-gamma centering constraint in the conjugated moving CIR pivot. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTiltKernelGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTiltKernelGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K" => cirConstantMarginalGraph hν hr j heavy
local notation "W" => (K : Type)
local notation "P" => cirConstantMarginalProjection hν hr j heavy
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "M" => cirClosedEnergyMarginal hν hr j heavy

private noncomputable abbrev damp (α y : ℝ) := Real.exp ((-α/2)*y)

private theorem contDiff_damp (α : ℝ) : ContDiff ℝ ∞ (damp α) :=
  Real.contDiff_exp.comp (show ContDiff ℝ ∞ (fun y : ℝ => (-α/2)*y) from contDiff_const.mul contDiff_id)

private theorem deriv_damp (α y : ℝ) : deriv (damp α) y = (-α/2)*damp α y := by
  have h₁ : HasDerivAt (fun x : ℝ => (-α/2)*x) (-α/2) y := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul (-α/2)
  change deriv (fun x => Real.exp ((-α/2)*x)) y = (-α/2)*Real.exp ((-α/2)*y)
  first | exact h₁.exp.deriv | exact h₁.exp.deriv.trans (mul_comm _ _)

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] in
include hν in
private theorem norm_damp_le (α : ℝ) (hα : 0 ≤ α) : ∀ᵐ z ∂μe, ‖damp α z.2‖ ≤ 1 :=
  (cirEnergyMeasure_ae_factor_pos hν j heavy).mono fun z hz => by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.le

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] in
include hν in
private theorem norm_deriv_damp_le (α : ℝ) (hα : 0 ≤ α) :
    ∀ᵐ z ∂μe, ‖deriv (damp α) z.2‖ ≤ α/2 :=
  (norm_damp_le hν j heavy α hα).mono fun z hz => by
    rw [deriv_damp,norm_mul,Real.norm_of_nonpos (by linarith : -α/2 ≤ 0),neg_div,neg_neg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ α/2)

/-- The inverse exponential conjugation is a bounded factor multiplier
on the fixed physical energy graph at either stationary weight. -/
noncomputable def cirEnergyGraph_inverseTilt (α : ℝ) (hα : 0 ≤ α) : V →L[ℝ] V :=
  cirClosedEnergyGraph_mulFactor hν hr j heavy (damp α) (contDiff_damp α)
    (norm_damp_le hν j heavy α hα) (norm_deriv_damp_le hν j heavy α hα)

/-- Original gamma centering of a field in the conjugated moving pivot
is obtained by undoing the exponential conjugation before projection. -/
noncomputable def cirMovingCenteredObservation (α : ℝ) (hα : 0 ≤ α) : V →L[ℝ] W :=
  (P).comp (cirEnergyGraph_inverseTilt hν hr j heavy α hα)

include hν hr in
private theorem integral_damp_gamma (α : ℝ) (hα : 0 ≤ α) :
    (∫ y, damp α y ∂gammaMeasure ν rate) = (rate/(rate+α/2))^ν := by
  have h := integral_gammaMeasure_expTilt_pow (lt_trans zero_lt_one hν) hr
    (show -α/2 < rate by linarith) 0
  simpa only [damp,pow_zero,mul_one,Nat.cast_zero,add_zero,sub_neg_eq_add,neg_div,div_self (Real.Gamma_pos_of_pos (lt_trans zero_lt_one hν)).ne'] using h

private theorem factorConstant_moving_marginal (α : ℝ) (hα : 0 ≤ α) (u : W) :
    M (cirEnergyGraph_inverseTilt hν hr j heavy α hα u.val) =
      ((rate/(rate+α/2))^ν) • M u.val := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let f := M u.val
  let m := (rate/(rate+α/2))^ν
  let v := cirEnergyGraph_inverseTilt hν hr j heavy α hα u.val
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  have hAC := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j heavy)
  have he : S v =ᵐ[w.prod γ] fun z => damp α z.2*f z.1 := by
    filter_upwards [hAC.ae_eq (cirClosedEnergyGraph_mulFactor_value_ae hν hr j heavy
      (damp α) (contDiff_damp α) (norm_damp_le hν j heavy α hα) (norm_deriv_damp_le hν j heavy α hα) u.val),
      hAC.ae_eq (cirConstantMarginalGraph_component_ae hν hr j heavy u 0)] with z hv hu
    change S v z = damp α z.2*S u.val z at hv
    change S u.val z = f z.1 at hu
    rw [hv,hu]
  apply Lp.ext
  filter_upwards [cirClosedEnergyMarginal_ae hν hr j heavy v,
    Measure.ae_ae_of_ae_prod he,Lp.coeFn_smul m f] with x hx hxe hs
  change M v x = (m • f) x
  rw [hx,integral_congr_ae hxe,integral_mul_const,integral_damp_gamma hν hr α hα,hs,Pi.smul_apply,smul_eq_mul]

/-- On the common factor-constant section the moving observation acts
by the strictly positive scalar gamma Laplace transform. -/
theorem cirMovingCenteredObservation_section (α : ℝ) (hα : 0 ≤ α) (u : W) :
    cirMovingCenteredObservation hν hr j heavy α hα u.val = ((rate/(rate+α/2))^ν) • u := by
  let m := (rate/(rate+α/2))^ν
  let z := cirMovingCenteredObservation hν hr j heavy α hα u.val
  have he : M z.val = m • M u.val :=
    (cirClosedConstantMeanLift_marginal hν hr j heavy _).trans (factorConstant_moving_marginal hν hr j heavy α hα u)
  have hz : M (z-m • u).val = 0 := by
    change M (z.val-m • u.val) = 0
    rw [map_sub,map_smul,he,sub_self]
  have hP := (cirConstantMarginalProjection_apply_eq_zero_iff hν hr j heavy (z-m • u).val).mpr hz
  have hs : P (z-m • u).val = z-m • u :=
    DFunLike.congr_fun (cirConstantMarginalProjection_section hν hr j heavy) (z-m • u)
  exact sub_eq_zero.mp (hs.symm.trans hP)

private noncomputable def scalarKernelSectionEquiv (m : ℝ) (hm : m ≠ 0) : W ≃L[ℝ] W := by
  refine ContinuousLinearEquiv.equivOfInverse (m • ContinuousLinearMap.id ℝ W)
    (m⁻¹ • ContinuousLinearMap.id ℝ W) ?_ ?_
  · intro x
    change m⁻¹ • (m • x) = x
    rw [smul_smul,inv_mul_cancel₀ hm,one_smul]
  · intro x
    change m • (m⁻¹ • x) = x
    rw [smul_smul,mul_inv_cancel₀ hm,one_smul]

/-- The spatial fixed marginal kernel transports to the original-gamma
centered space in the moving conjugated pivot. -/
noncomputable def cirMovingCenteredKernelEquiv (α : ℝ) (hα : 0 ≤ α) :
    (P).ker ≃L[ℝ] (cirMovingCenteredObservation hν hr j heavy α hα).ker := by
  let m := (rate/(rate+α/2))^ν
  have hm : 0 < m := Real.rpow_pos_of_pos (div_pos hr (by positivity)) _
  let E := scalarKernelSectionEquiv hν hr j heavy m hm.ne'
  refine kernelEquiv_of_sharedSection P (cirMovingCenteredObservation hν hr j heavy α hα)
    (K).subtypeL E (cirConstantMarginalProjection_section hν hr j heavy) ?_
  ext1 u
  change cirMovingCenteredObservation hν hr j heavy α hα u.val = m • u
  exact cirMovingCenteredObservation_section hν hr j heavy α hα u

end DufetelleMath.MathematicalFinance
