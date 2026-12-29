/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenPrice
import DufetelleMath.MathematicalFinance.CIRMovingCurrentRestriction

/-! Separate the mixed and pure price parts of the local current at the light weight. -/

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

private theorem moving_covariance_scalar {m : ℝ} (hm : 0 < m)
    (b k c y z t p : ℝ) : b + c/k*y + (t*m+c*z)*p/Real.sqrt m - (b+t*(Real.sqrt m*p)) =
      c * (1/k*y + z*p/Real.sqrt m) := by
  have he : t*m*p/Real.sqrt m = t*(Real.sqrt m*p) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hm).ne']
    calc
      _ = t*(Real.sqrt m)^2*p := by rw [Real.sq_sqrt hm.le]
      _ = _ := by ring
  rw [add_mul,add_div,he]
  ring

theorem cirMovingCovarianceCurrent_ae (hc : Cov) (u : V) :
    (F u-P₀ u : H) =ᵐ[μe] fun z => d.c z.1 *
      (1/δ*G u z + (ν-rate*z.2)*S u z/Real.sqrt (rate*z.2/ν)) := by
  filter_upwards [Lp.coeFn_sub (F u) (P₀ u),cirMovingLocalCurrent_ae hν hr j s ξ d α false u,
    cirMovingFrozenPrice_ae hν hr j false s d u,
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν (j:ℝ) false] with z h hf hp hy
  rw [h,Pi.sub_apply,hf,hp,← hc]
  exact moving_covariance_scalar (div_pos (mul_pos hr hy) (zero_lt_one.trans hν)) _ _ _ _ _ _ _

end DufetelleMath.MathematicalFinance
