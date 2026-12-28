/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScalarCurrent

/-! The correction for a prescribed marginal has exactly the physical
scalar price form on the moving test family. There is no smallness
assumption on the market level. -/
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

open DufetelleMath.MeasureTheory

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)] in
include hν hr in
private theorem lift_price_ae {a : B₀} {f : ℝ → ℝ} (h : a =ᵐ[w] f) :
    lift a =ᵐ[μe] fun z => f z.1 := by
  let _ : IsProbabilityMeasure (gammaMeasure ν rate) :=
    isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  have he : ∀ᵐ z ∂μe, a z.1 = f z.1 := by
    rw [cirLightEnergyMeasure_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst (μ := w) (ν := gammaMeasure ν rate)).ae h
  exact (cirLightPriceCoefficientLift_ae hν hr (j:ℝ) a).trans he

theorem cirMovingLocalForm_scalar (a D c L : B₀) (ha : a =ᵐ[w] s.a)
    (hd : D =ᵐ[w] d.D) (hc : c =ᵐ[w] d.c) (hL : L =ᵐ[w] d.score)
    (hcov : ∀ x, d.c x / Real.sqrt (rate/ν) = s.ρ x * Real.sqrt (s.a x) * ξ)
    (u v : W) : A u.val v.val =
    weightedScalarPriceForm M Z ((1/2 : ℝ) • a) D
      (bochnerScalarMul L ((1/2 : ℝ) • a)) (bochnerScalarMul L D+0) u v := by
  have he := cirMovingLocalForm_zeroTilt hν hr j s ξ d (lift a) (lift D) (lift c) (lift L)
    (lift_price_ae hν hr j ha) (lift_price_ae hν hr j hd)
    (lift_price_ae hν hr j hc) (lift_price_ae hν hr j hL) hcov u.val v
  have hq : (0 : B₂) =ᵐ[μe] fun z => (0 : B₀) z.1 := by
    simpa only [map_zero] using cirLightPriceCoefficientLift_ae hν hr (j:ℝ) 0
  have hh := cirFullLinearizedSpatialForm_on_constantMarginals hν hr (j:ℝ) ξ
    (lift a) (lift D) (lift c) (lift L) 0 a D c L 0
    (cirLightPriceCoefficientLift_ae hν hr (j:ℝ) a)
    (cirLightPriceCoefficientLift_ae hν hr (j:ℝ) D)
    (cirLightPriceCoefficientLift_ae hν hr (j:ℝ) c)
    (cirLightPriceCoefficientLift_ae hν hr (j:ℝ) L) hq u v
  have hh' := cirFullLinearizedSpatialForm_on_marginal hν hr (j:ℝ) ξ
    (lift a) (lift D) (lift c) (lift L) 0 u
  exact he.trans ((DFunLike.congr_fun hh' v.val).symm.trans hh)

private theorem scalar_part {x y z p : ℝ} (h : x = y+z) (hy : y = 0) (hp : x = p) :
    z = p := by simpa only [h,hy,zero_add] using hp

include ξ in
theorem cirMovingPhysicalRankLoad_scalar (α : ℝ) (hα : 0 ≤ α) (hβ : α ≤ rate/4)
    (a D c L : B₀) (ha : a =ᵐ[w] s.a)
    (hd : D =ᵐ[w] d.D) (hc : c =ᵐ[w] d.c) (hL : L =ᵐ[w] d.score)
    (hcov : ∀ x, d.c x / Real.sqrt (rate/ν) = s.ρ x * Real.sqrt (s.a x) * ξ)
    (u v : W) :
    cirMovingPhysicalRankLoad hν hr (j:ℝ) false s d α hβ u.val
      (cirEnergyGraph_inverseTilt hν hr (j:ℝ) false α hα v.val) =
    weightedScalarPriceForm M Z ((1/2 : ℝ) • a) D
      (bochnerScalarMul L ((1/2 : ℝ) • a)) (bochnerScalarMul L D+0) u v := by
  have hz : (0:ℝ) ≤ rate/4 := by linarith
  have ht := cirMovingCorrectedForm_light_constantTest_zero hν hr j s ξ d 0 le_rfl hz hcov u.val v
  let E := cirMovingCorrectedForm hν hr j false s ξ d 0 le_rfl hz
  have ht' : E u.val v.val = 0 :=
    (congrArg (E u.val) (cirEnergyGraph_inverseTilt_zero hν hr (j:ℝ) v.val)).symm.trans ht
  have he := cirMovingLocalForm_scalar hν hr j s ξ d a D c L ha hd hc hL hcov u v
  have hf := DFunLike.congr_fun (cirMovingLocalForm_light hν hr j s ξ d 0 le_rfl hz u.val) v.val
  exact (cirMovingPhysicalRankLoad_cancel hν hr (j:ℝ) false s d α hα hβ u.val v.val).trans
    (scalar_part hf ht' he)

end DufetelleMath.MathematicalFinance
