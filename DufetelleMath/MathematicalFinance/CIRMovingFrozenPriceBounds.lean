/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenPrice

/-! Locality and uniform operator bounds for the two price terms. -/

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
  (j : ℤ) (heavy : Bool) (s : CIRMovingSurfaceAt a₀ a₁ r)
  (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) heavy false
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) heavy α
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) heavy (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) heavy d
local notation "W" => cirMovingFactorCorrection hν hr (j : ℝ) heavy
local notation "T" => cirMovingAffineDrift hν hr (j : ℝ) heavy d
local notation "F" => cirMovingLocalCurrent hν hr j heavy s ξ d α
local notation "N" => cirEnergyNegativePart (j:ℝ) heavy
local notation "Loc" => HasCIRNegativeMask N (fun (u : V) z => S u z)
local notation "R" => (Real.sqrt (rate/ν)) • M
local notation "C" => Real.sqrt (rate/ν)*cirHardyMultiplierBudget ν rate false
local notation "D₀" => cirMovingPriceMap μe d.smooth_D.continuous.measurable d.abs_D_le
local notation "P₀" => cirMovingFrozenPrice hν hr j heavy s d
local notation "P₁" => cirMovingFrozenValue hν hr j heavy s

theorem cirMovingFrozenPrice_mask : Loc P₀ := by
  intro u
  filter_upwards [cirEnergyNegativePart_jet_ae (j:ℝ) heavy u,
    cirMovingFrozenPrice_ae hν hr j heavy s d u,
    cirMovingFrozenPrice_ae hν hr j heavy s d (N u)] with z he hu hn
  rw [hn,hu,he 1,he 0]
  ring

theorem cirMovingFrozenValue_mask : Loc P₁ := by
  intro u
  filter_upwards [cirEnergyNegativePart_jet_ae (j:ℝ) heavy u,
    cirMovingFrozenValue_ae hν hr j heavy s u,
    cirMovingFrozenValue_ae hν hr j heavy s (N u)] with z he hu hn
  rw [hn,hu,he 0]
  ring

theorem norm_cirMovingRootMass_le : ‖(R)‖ ≤ C := by
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr (j:ℝ) heavy false) (Real.sqrt_nonneg _)

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)] in
theorem norm_cirMovingHalfMap_le : ‖s.halfMap μe‖ ≤ a₁/2 :=
  DufetelleMath.MeasureTheory.norm_boundedRealLpMultiplier_le s.measurable_half
    (div_nonneg s.upper_pos.le (by norm_num)) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact s.half_bound z.1)

theorem norm_cirMovingFrozenPrice_le : ‖P₀‖ ≤ a₁/2 + B*C := by
  have ha := norm_cirMovingHalfMap_le (ν := ν) (rate := rate) j heavy s
  have hx : ‖X‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 1
  have hD := norm_cirMovingPriceMap_le μe d.smooth_D.continuous.measurable d.abs_D_le
  exact (norm_add_le ((s.halfMap μe).comp X) ((D₀).comp (R))).trans (add_le_add
    ((cirMovingComp_norm_le ha hx).trans_eq (mul_one _))
    (cirMovingComp_norm_le hD (norm_cirMovingRootMass_le hν hr j heavy)))

theorem norm_cirMovingFrozenValue_le : ‖P₁‖ ≤ a₁/2*C :=
  cirMovingComp_norm_le (norm_cirMovingHalfMap_le (ν := ν) (rate := rate) j heavy s)
    (norm_cirMovingRootMass_le hν hr j heavy)

end DufetelleMath.MathematicalFinance
