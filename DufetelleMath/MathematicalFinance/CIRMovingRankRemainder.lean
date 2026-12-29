/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankZeroPair

/-! The remainder after subtracting the pure price part is the half-covariance rank current. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false α
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) false d
local notation "F" => cirMovingLocalCurrent hν hr j false s ξ d α
local notation "P₀" => cirMovingFrozenPrice hν hr j false s d
local notation "P₁" => cirMovingFrozenValue hν hr j false s
local notation "δ" => Real.sqrt (rate/ν)
local notation "Cov" => (∀ x, d.c x / δ = s.ρ x * Real.sqrt (s.a x) * ξ)

local notation "R" => cirRankProfileLift hν hr (j:ℝ)
local notation "K" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).1 0
local notation "Kx" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).2 1
local notation "F₀" => cirMovingPhysicalRank hν hr (j:ℝ) false s d 0 (by linarith)
local notation "D[" h "]" => cirPivotInverseTilt hν (rate := rate) (j:ℝ) false α h
local notation "T[" h "]" => cirEnergyGraph_inverseTilt hν hr (j:ℝ) false α h

local notation "G₀" => cirMovingClosedVerticalGradient hν hr (j:ℝ) false 0

private theorem rank_split_scalar {m : ℝ} (hm : 0 < m)
    (a k b c y z : ℝ) :
    a*k+(b*m+c*y/2)*z/Real.sqrt m - (a*k + b*(Real.sqrt m*z)) =
      c*(1/2)*(y*z/Real.sqrt m) := by
  apply (sub_eq_iff_eq_add).mpr
  field_simp [Real.sqrt_pos.mpr hm]
  linear_combination -2*b*z*Real.sq_sqrt hm.le

theorem cirMovingRank_slope_zero : (G₀) = Y := by
  ext u : 1
  change Y u - ((0:ℝ)/2) • cirClosedEnergyGraph_hardyMul hν hr (j:ℝ) false false u = Y u
  rw [zero_div,zero_smul,sub_zero]

theorem cirMovingRank_mixed_ae (u : V) :
    (F₀ u - P₀ (R u) : H) =ᵐ[μe] fun z => d.c z.1 * (1/2) *
      (1/δ * G₀ (R u) z + (ν-rate*z.2)*S (R u) z/Real.sqrt (rate*z.2/ν)) := by
  have he := cirMovingRankProfile_components hν hr j u
  rw [cirMovingRank_slope_zero,he.2.2]
  filter_upwards [Lp.coeFn_sub (F₀ u) (P₀ (R u)),cirMovingPhysicalRank_zero_ae hν hr j s d u,
    cirMovingFrozenPrice_ae hν hr j false s d (R u),he.1,he.2.1,Lp.coeFn_zero ℝ 2 μe,
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν (j:ℝ) false] with z h h₀ hf hs hx hz hy
  rw [h,Pi.sub_apply,h₀,hf,hs,hx,hz,Pi.zero_apply,mul_zero,zero_add]
  exact rank_split_scalar (div_pos (mul_pos hr hy) (zero_lt_one.trans hν)) _ _ _ _ _ _

end DufetelleMath.MathematicalFinance
