/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightMarginalFluxProjection
import DufetelleMath.MathematicalFinance.CIRStationaryEnergyBudgets
import Foundations.MeasureTheory.BoundedRealLpMultiplier

/-! Testing the stationary section with variable price coefficients.
Horizontal cancellation is exact before the exponential perturbation. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

/-- Operator norm bound for the product of two pivot fields and a
bounded coefficient. -/
theorem cirAbsPivotPairing_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (f g : Lp ℝ 2 μ) {b : Z → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : AEStronglyMeasurable b μ) (hc : ∀ᵐ z ∂μ, |b z| ≤ B) :
    |∫ z, b z * f z * g z ∂μ| ≤ B * ‖f‖ * ‖g‖ := by
  have hc' : ∀ᵐ z ∂μ, ‖b z‖ ≤ B := by simpa only [Real.norm_eq_abs] using hc
  let L := boundedRealLpMultiplier (p := 2) hb hc'
  have he : (∫ z, b z * f z * g z ∂μ) = inner ℝ (L f) g := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [boundedRealLpMultiplier_ae hb hc' f] with z hz
    change L f z = _ at hz
    rw [Real.inner_apply,hz]
  rw [he,←Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (L.le_of_opNorm_le (norm_boundedRealLpMultiplier_le hb hB hc') f) (norm_nonneg _))

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Z" => (Lp ℝ 2 W : Type)
local notation "γ" => gammaMeasure ν rate
local notation "T" => cirRankOneFactorLift hν hr j false false
local notation "P" => cirLightFluxGammaMoment hν hr j

/-- A price multiplier passes through the light factor pairing. -/
theorem cirLightRankSection_test (f : Z) (v : H)
    {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b) (hc : ∀ x, |b x| ≤ B) :
    (∫ z, b z.1 * T f z * v z ∂μ) = ∫ x, b x * f x * P v x ∂W := by
  let _ : IsLocallyFiniteMeasure W := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  let G (z : ℝ × ℝ) := b z.1 * f z.1 * (Real.sqrt (rate*z.2/ν) * v z)
  have he : (fun z => b z.1 * T f z * v z) =ᵐ[μ] G := by
    filter_upwards [cirRankOneFactorLift_ae hν hr j false false f] with z hz
    change T f z = f z.1 * Real.sqrt (rate*z.2/ν) at hz
    rw [hz]
    unfold G
    ring
  have hi : Integrable G ((W).prod γ) := by
    rw [←cirLightEnergyMeasure_eq_prod]
    have hi := ((Lp.memLp (T f)).integrable_mul (Lp.memLp v)).bdd_mul
      ((hb.comp measurable_fst).aestronglyMeasurable)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hc z.1)
    refine hi.congr ?_
    filter_upwards [he] with z hz
    exact (mul_assoc (b z.1) (T f z) (v z)).symm.trans hz
  have heq : (∫ z, G z ∂μ) = ∫ z, G z ∂(W).prod γ :=
    congrArg (fun m => ∫ z, G z ∂m) (cirLightEnergyMeasure_eq_prod ν rate j)
  rw [integral_congr_ae he,heq,integral_prod G hi]
  apply integral_congr_ae
  filter_upwards [cirLightFluxGammaMoment_ae hν hr j v] with x hx
  simp only [G,integral_const_mul,hx]

/-- At every price the horizontal residual is orthogonal to the
stationary section, even with a nonconstant variance multiplier. -/
theorem cirLightRankSection_cancel (X : H)
    {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b) (hc : ∀ x, |b x| ≤ B) :
    (∫ z, b z.1 * T (P X) z * (X - T (P X)) z ∂μ) = 0 := by
  rw [cirLightRankSection_test hν hr j _ _ hb hc,map_sub,
    cirLightFluxGammaMoment_rankOneFactorLift,sub_self]
  refine Eq.trans (integral_congr_ae ?_) (integral_zero ℝ _)
  filter_upwards [Lp.coeFn_zero ℝ 2 W] with x hx
  rw [hx,Pi.zero_apply,mul_zero]

end DufetelleMath.MathematicalFinance
