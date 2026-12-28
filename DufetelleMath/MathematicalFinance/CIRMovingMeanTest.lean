/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightFluxMarginalZero
import DufetelleMath.MathematicalFinance.CIRMovingTimeWindow

/-! A current with zero normalized gamma moment annihilates the
horizontal test coordinate of any factor-constant jet. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℝ) (d : CIRMovingDriftAt B) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "U" => cirMovingPriceCorrection hν hr j false d
local notation "W" => cirConstantMarginalGraph hν hr j false
local notation "M" => cirClosedEnergyMarginal hν hr j false
local notation "Z" => cirClosedEnergyMarginalDerivative hν hr j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "γ" => gammaMeasure ν rate

theorem cirMovingPriceTest_constant_ae (v : W) :
    (X v.val + U v.val : H) =ᵐ[μ] fun z => Real.sqrt (rate*z.2/ν) *
      (Z v.val z.1 + d.score z.1 * M v.val z.1) := by
  filter_upwards [Lp.coeFn_add (X v.val) (U v.val),cirMovingPriceCorrection_ae hν hr j false d v.val,
    cirConstantMarginalGraph_component_ae hν hr j false v 0,
    cirConstantMarginalGraph_component_ae hν hr j false v 1] with z h hU hS hX
  change S v.val z = M v.val z.1 at hS
  change X v.val z = Real.sqrt (rate*z.2/ν) * Z v.val z.1 at hX
  rw [h,Pi.add_apply,hU,hS,hX]
  ring

theorem cirMovingPriceTest_constant_zero (f : H)
    (hf : cirLightFluxGammaMoment hν hr j f = 0) (v : W) :
    inner ℝ f (X v.val + U v.val) = 0 := by
  let _ : IsLocallyFiniteMeasure w :=
    IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  let g (x : ℝ) := Z v.val x + d.score x * M v.val x
  let a := X v.val + U v.val
  let p (z : ℝ × ℝ) := (Real.sqrt (rate*z.2/ν)*f z) * g z.1
  have he : (fun z => f z * a z) =ᵐ[μ] p := by
    filter_upwards [cirMovingPriceTest_constant_ae hν hr j d v] with z hz
    change a z = Real.sqrt (rate*z.2/ν) * g z.1 at hz
    dsimp only [p]
    rw [hz]
    ring
  have hi : Integrable p μ := ((Lp.memLp f).integrable_mul (Lp.memLp a)).congr he
  have hz : ∀ᵐ x ∂w, (∫ y, Real.sqrt (rate*y/ν)*f (x,y) ∂γ) = 0 := by
    have hc := cirLightFluxGammaMoment_ae hν hr j f
    rw [hf] at hc
    exact hc.symm.trans (Lp.coeFn_zero ℝ 2 w)
  have hμ : μ = Measure.prod w γ := cirLightEnergyMeasure_eq_prod ν rate j
  change inner ℝ f a = 0
  rw [L2.inner_def]
  calc
    _ = ∫ z, p z ∂μ := by
      apply integral_congr_ae
      filter_upwards [he] with z h
      rw [Real.inner_apply]
      exact h
    _ = ∫ _ : ℝ, (0 : ℝ) ∂w := by
      rw [hμ,integral_prod p (hμ ▸ hi)]
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      change (∫ y, (Real.sqrt (rate*y/ν)*f (x,y)) * g x ∂γ) = 0
      rw [integral_mul_const,hx,zero_mul]
    _ = 0 := integral_zero _ _

end DufetelleMath.MathematicalFinance
