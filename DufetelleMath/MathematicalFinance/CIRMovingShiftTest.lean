/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingShiftCoefficients
import DufetelleMath.MathematicalFinance.CIRMovingFluxLoad

/-! Test gradients under price translation and its adjoint. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j h : ℝ) (b : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j b)]

local notation "ν₀" => zero_lt_one.trans hν
local notation "μ" => cirEnergyMeasure ν rate j b
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j b false
local notation "P" => cirClosedEnergyGraph_priceShift ν₀ hr j h b
local notation "Q" => cirClosedEnergyGraph_priceShiftAdjoint hν hr j h b
local notation "D" => cirClosedEnergyGraph_priceShiftDual hν hr j h b
local notation "L" => cirPriceShiftLp (E := ℝ) ν₀ hr j h b
local notation "W" => cirPriceShiftWeight j h
local notation "U[" d "]" => cirMovingPriceCorrection hν hr j b d
local notation "Z" => cirMovingFactorCorrection hν hr j b
local notation "G[" a "]" => cirMovingClosedVerticalGradient hν hr j b a
local notation "co" => cirClosedEnergyGraph_priceShift_component_ae ν₀ hr j h b
local notation "adj" => cirClosedEnergyGraph_priceShiftAdjoint_component_ae hν hr j h b
local notation "ac" => quasiMeasurePreserving_cirPriceShift ν₀ hr j h b

omit [IsLocallyFiniteMeasure μ] in
include hν hr in
theorem cirMovingShift_back {f g : ℝ × ℝ → ℝ} (he : f =ᵐ[μ] g) :
    (fun z => f (z.1-h,z.2)) =ᵐ[μ] fun z => g (z.1-h,z.2) := by
  simpa only [Function.comp_def,sub_eq_add_neg] using
    (quasiMeasurePreserving_cirPriceShift ν₀ hr j (-h) b).ae_eq_comp he

omit [IsLocallyFiniteMeasure μ] in
theorem cirMovingShift_inner (f g g' : H)
    (hg : g =ᵐ[μ] fun z => W z.1 * g' (z.1-h,z.2)) :
    inner ℝ f g = inner ℝ (L f) g' := by
  rw [L2.inner_def,L2.inner_def]
  simp only [Real.inner_apply]
  rw [cirPriceShiftLp_weighted_pairing ν₀ hr j h b f g']
  apply integral_congr_ae
  filter_upwards [hg] with z hz
  rw [hz]

theorem cirMovingShift_state (v : V) :
    S (Q v) =ᵐ[μ] fun z => W z.1*S v (z.1-h,z.2) := adj v 0

theorem cirMovingShift_horizontal (d : CIRMovingDriftAt B) (v : V) :
    (X (Q v) + U[d] (Q v) : H) =ᵐ[μ]
      fun z => W z.1*(X v + U[d.priceShift j h] v : H) (z.1-h,z.2) := by
  let e := d.priceShift j h
  have hx : X (Q v) =ᵐ[μ] fun z => W z.1*(X v (z.1-h,z.2)+
      (cirPriceBandScore j (z.1-h)-cirPriceBandScore j z.1)*Real.sqrt (rate*z.2/ν)*S v (z.1-h,z.2)) :=
    adj v 1
  filter_upwards [hx,cirMovingShift_state hν hr j h b v,
    Lp.coeFn_add (X (Q v)) (U[d] (Q v)),cirMovingShift_back hν hr j h b (Lp.coeFn_add (X v) (U[e] v)),
    cirMovingPriceCorrection_ae hν hr j b d (Q v),
    cirMovingShift_back hν hr j h b (cirMovingPriceCorrection_ae hν hr j b e v)]
    with z h₀ hs h₁ h₂ h₃ h₄
  change (X (Q v) + U[d] (Q v) : H) z = W z.1*(X v + U[e] v : H) (z.1-h,z.2)
  rw [h₁,h₂,Pi.add_apply,Pi.add_apply,h₃,h₄,hs,h₀]
  simp only [e,CIRMovingDriftAt.priceShift,sub_add_cancel]
  ring

theorem cirMovingShift_vertical (α : ℝ) (v : V) :
    (G[-α] (Q v) + Z (Q v) : H) =ᵐ[μ]
      fun z => W z.1*(G[-α] v + Z v : H) (z.1-h,z.2) := by
  have hy : Y (Q v) =ᵐ[μ] fun z => W z.1*Y v (z.1-h,z.2) := adj v 2
  filter_upwards [hy,cirMovingShift_state hν hr j h b v,
    Lp.coeFn_add (G[-α] (Q v)) (Z (Q v)),cirMovingShift_back hν hr j h b (Lp.coeFn_add (G[-α] v) (Z v)),
    cirMovingClosedVerticalGradient_ae hν hr j b (-α) (Q v),
    cirMovingShift_back hν hr j h b (cirMovingClosedVerticalGradient_ae hν hr j b (-α) v),
    cirMovingFactorCorrection_ae hν hr j b (Q v),
    cirMovingShift_back hν hr j h b (cirMovingFactorCorrection_ae hν hr j b v)]
    with z h₀ hs h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,h₂,Pi.add_apply,Pi.add_apply,h₃,h₄,h₅,h₆,hs,h₀]
  ring

end DufetelleMath.MathematicalFinance
