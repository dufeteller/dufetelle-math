/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingHorizontalCoercivity

/-! Principal energy for an elliptic reference surface on the closed
moving graph. The horizontal input to the correlated square is the
residual after removal of a rank-one section. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory
open private norm_L2_eq_integral_square from DufetelleMath.MathematicalFinance.CIRClosedPrincipalEnergy

/-- Price-dependent ellipticity in the physical principal energy. -/
theorem cirSurfacePrincipalEnergy_coercivity {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (X Y : Lp ℝ 2 μ) {a ρ : Z → ℝ} {a₀ a₁ ξ r : ℝ} (ha₀ : 0 ≤ a₀)
    (ha : AEStronglyMeasurable a μ) (hae : ∀ᵐ z ∂μ, a₀ ≤ a z ∧ a z ≤ a₁)
    (hr : r ≤ 1) (hρ : AEStronglyMeasurable ρ μ) (hρb : ∀ᵐ z ∂μ, |ρ z| ≤ r) :
    (1-r)/2*(a₀*‖X‖^2+ξ^2*‖Y‖^2) ≤
      ∫ z, a z/2*(X z)^2 + ρ z*Real.sqrt (a z)*ξ*X z*Y z + ξ^2/2*(Y z)^2 ∂μ := by
  have hm : AEStronglyMeasurable (fun z => Real.sqrt (a z)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable ha
  have hb : ∀ᵐ z ∂μ, ‖Real.sqrt (a z)‖ ≤ Real.sqrt a₁ := by
    filter_upwards [hae] with z hz
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hz.2
  let U := boundedRealLpMultiplier hm hb X
  have hu : U =ᵐ[μ] fun z => Real.sqrt (a z)*X z := boundedRealLpMultiplier_ae hm hb X
  have he : a₀*‖X‖^2 ≤ ‖U‖^2 := by
    rw [norm_L2_eq_integral_square, norm_L2_eq_integral_square, ←integral_const_mul]
    refine integral_mono_ae ((Lp.memLp X).integrable_sq.const_mul _) (Lp.memLp U).integrable_sq ?_
    filter_upwards [hu,hae] with z h hz
    rw [h,mul_pow,Real.sq_sqrt (ha₀.trans hz.1)]
    exact mul_le_mul_of_nonneg_right hz.1 (sq_nonneg _)
  have hc := cirLocalPrincipalEnergy_coercivity U Y (ξ := ξ) zero_le_one hρ hρb
  rw [Real.sqrt_one,one_mul] at hc
  refine (mul_le_mul_of_nonneg_left (add_le_add_left he (ξ^2*‖Y‖^2))
    (show 0 ≤ (1-r)/2 by positivity)).trans (hc.trans (le_of_eq ?_))
  apply integral_congr_ae
  filter_upwards [hu,hae] with z h hz
  rw [h,mul_pow,Real.sq_sqrt (ha₀.trans hz.1)]
  ring

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "Z" => (Lp ℝ 2 W : Type)
local notation "T" => cirRankOneFactorLift hν hr (j : ℝ) heavy false

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

/-- Correlated local square on the closed moving graph, with a uniform
horizontal margin for every price section. The remaining cross term
against the section must be estimated separately. -/
theorem cirMovingSurfacePrincipal_coercivity (α : ℝ) (hα : 0 ≤ α) (hstrip : α ≤ rate/4)
    (u : V) (hu : cirMovingCenteredObservation hν hr (j : ℝ) heavy α hα u = 0)
    (f : Z) (Y : H) {a ρ : ℝ × ℝ → ℝ} {a₀ a₁ ξ r : ℝ} (ha₀ : 0 ≤ a₀)
    (ha : AEStronglyMeasurable a μ) (hae : ∀ᵐ z ∂μ, a₀ ≤ a z ∧ a z ≤ a₁)
    (hr₁ : r ≤ 1) (hρ : AEStronglyMeasurable ρ μ) (hρb : ∀ᵐ z ∂μ, |ρ z| ≤ r) :
    let R := X u - T f
    (1-r)/2*(a₀*(‖X u‖ / cirMovingGradientConstant ν rate)^2+ξ^2*‖Y‖^2) ≤
      ∫ z, a z/2*(R z)^2 + ρ z*Real.sqrt (a z)*ξ*R z*Y z + ξ^2/2*(Y z)^2 ∂μ := by
  intro R
  have hc : ‖X u‖ / cirMovingGradientConstant ν rate ≤ ‖R‖ := by
    rw [div_le_iff₀ (cirMovingGradientConstant_pos ν rate),mul_comm]
    exact cirMovingCenteredHorizontal_coercivity hν hr j heavy α hα hstrip u hu f
  refine le_trans ?_ (cirSurfacePrincipalEnergy_coercivity R Y ha₀ ha hae hr₁ hρ hρb)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp := cirMovingGradientConstant_pos ν rate
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) ha₀) le_rfl

end DufetelleMath.MathematicalFinance
