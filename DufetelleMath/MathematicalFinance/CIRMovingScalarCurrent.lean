/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankOutput
import DufetelleMath.MathematicalFinance.CIRMovingCurrentRestriction
import DufetelleMath.MathematicalFinance.CIRMovingConstantTest
import DufetelleMath.MathematicalFinance.CIRCollectedMarginalForm
import DufetelleMath.MathematicalFinance.CIRLightPriceCoefficientLift

/-! Comparison of the fixed local current at tilt zero with the
original gamma formulation used by the scalar marginal solver. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
    (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B)
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "W" => cirConstantMarginalGraph hν hr (j:ℝ) false
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "F" => cirMovingLocalCurrent hν hr j false s ξ d 0
local notation "A" => cirMovingLocalForm hν hr j false s ξ d 0
local notation "U" => cirMovingPriceCorrection hν hr (j:ℝ) false d
local notation "G" => cirMovingClosedVerticalGradient hν hr (j:ℝ) false 0
local notation "B₂" => (Lp ℝ ⊤ μe : Type)
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j:ℝ))
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "lift" => cirLightPriceCoefficientLift hν hr (j:ℝ)
local notation "M" => (cirClosedEnergyMarginal hν hr (j:ℝ) false).comp (W).subtypeL
local notation "Z" => (cirClosedEnergyMarginalDerivative hν hr (j:ℝ) false).comp (W).subtypeL

theorem cirMovingVertical_zeroTilt (u : V) : G u = Y u := by
  apply Lp.ext
  filter_upwards [cirMovingClosedVerticalGradient_ae hν hr (j:ℝ) false 0 u] with z h
  simpa only [zero_div,zero_mul,sub_zero] using h

theorem cirMovingLocalCurrent_zeroTilt (a D c : B₂) (ha : a =ᵐ[μe] fun z => s.a z.1)
    (hd : D =ᵐ[μe] fun z => d.D z.1) (hc : c =ᵐ[μe] fun z => d.c z.1)
    (hcov : ∀ x, d.c x / Real.sqrt (rate/ν) = s.ρ x * Real.sqrt (s.a x) * ξ)
    (u : V) : F u = cirLocalHorizontalFlux hν hr (j:ℝ) false a D c u := by
  let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr (j:ℝ) true
  apply Lp.ext
  have he := cirMovingLocalCurrent_ae hν hr j s ξ d 0 false u
  rw [cirMovingVertical_zeroTilt hν hr j u] at he
  filter_upwards [he,cirLocalHorizontalFlux_ae hν hr (j:ℝ) false a D c u,ha,hd,hc]
    with z hf hg hat hdt hct
  rw [hf,hg,hat,hdt,hct,hcov]

theorem cirMovingLocalForm_zeroTilt (a D c L : B₂) (ha : a =ᵐ[μe] fun z => s.a z.1)
    (hd : D =ᵐ[μe] fun z => d.D z.1) (hc : c =ᵐ[μe] fun z => d.c z.1)
    (hL : L =ᵐ[μe] fun z => d.score z.1)
    (hcov : ∀ x, d.c x / Real.sqrt (rate/ν) = s.ρ x * Real.sqrt (s.a x) * ξ)
    (u : V) (v : W) : A u v.val =
      cirLocalSpatialForm hν hr ξ (j:ℝ) false a D c L 0 0 u v.val := by
  have hv := cirMovingVerticalTest_constant_zero hν hr j 0 le_rfl v
  rw [cirEnergyGraph_inverseTilt_zero] at hv
  have hy : Y v.val = 0 := cirConstantMarginalGraph_factorGradient_zero hν hr (j:ℝ) false v
  rw [cirMovingLocalForm_apply,hv,inner_zero_right,mul_zero,add_zero,
    cirMovingLocalCurrent_zeroTilt hν hr j s ξ d a D c ha hd hc hcov u,
    L2.inner_def,cirLocalSpatialForm_integral,hy]
  have hq : (∫ z, (0 : B₂) z * S u z * S v.val z ∂μe) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ ⊤ μe] with z hz
    rw [hz,Pi.zero_apply,zero_mul,zero_mul]
  rw [hq,add_zero]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (X v.val) (U v.val),cirMovingPriceCorrection_ae hν hr (j:ℝ) false d v.val,
    hL,Lp.coeFn_zero ℝ 2 μe,Lp.coeFn_zero ℝ ⊤ μe] with z hx hu hl h₀ h₁
  rw [Real.inner_apply,hx,Pi.add_apply,hu,hl,h₀,h₁]
  simp only [Pi.zero_apply,zero_mul,add_zero,mul_zero]

end DufetelleMath.MathematicalFinance
