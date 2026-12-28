/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceCenterEquivalence
import DufetelleMath.MathematicalFinance.CIRPriceMultiplier
import DufetelleMath.MathematicalFinance.CIRPriceShiftTranspose
import Foundations.Analysis.FixedPivotEmbedding

/-! Transposing the change of price center in the stationary CIR pivot mass. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The factor part of the density is unchanged when changing price
center. The only required multiplier is the ratio of price weights. -/
theorem cirEnergyDensity_center_ratio (ν rate j k : ℝ) (heavy : Bool) (z : ℝ × ℝ) :
    cirEnergyDensity ν rate k heavy z =
      cirPriceShiftWeight j (k-j) z.1*cirEnergyDensity ν rate j heavy z := by
  have h := cirEnergyDensity_priceShift ν rate j (k-j) heavy z
  have he : cirEnergyDensity ν rate j heavy (z.1-(k-j),z.2) = cirEnergyDensity ν rate k heavy z := by
    simp only [cirEnergyDensity,cirPriceBandWeight]
    rw [show z.1-(k-j)-j = z.1-k by ring]
  exact he.symm.trans h

/-- Integrating at the target center is the same as integrating with the
bounded price ratio against the source energy measure. -/
theorem cirEnergy_integral_changeCenter {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j k : ℝ)
    (heavy : Bool) (f : ℝ × ℝ → ℝ) :
    (∫ z, f z ∂cirEnergyMeasure ν rate k heavy) =
      ∫ z, cirPriceShiftWeight j (k-j) z.1*f z ∂cirEnergyMeasure ν rate j heavy := by
  let d (i : ℝ) := cirEnergyDensity ν rate i heavy
  have hd (i : ℝ) : Measurable (fun z => ENNReal.ofReal (d i z)) :=
    (cirEnergyDensity_measurable ν rate i heavy).ennreal_ofReal
  have hD (i : ℝ) : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ENNReal.ofReal (d i z) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [cirEnergyMeasure_eq_withDensity,integral_withDensity_eq_integral_toReal_smul (hd k) (hD k),
    cirEnergyMeasure_eq_withDensity,integral_withDensity_eq_integral_toReal_smul (hd j) (hD j)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only [d]
    rw [ENNReal.toReal_ofReal (cirEnergyDensity_nonneg hν hr k heavy z),
      ENNReal.toReal_ofReal (cirEnergyDensity_nonneg hν hr j heavy z),smul_eq_mul,smul_eq_mul,
      cirEnergyDensity_center_ratio]
    ring

noncomputable local instance cirCenterMassGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenterMassGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μj" => cirEnergyMeasure ν rate j heavy
local notation "μk" => cirEnergyMeasure ν rate k heavy
local notation "Vj" => (cirClosedEnergyGraph ν rate μj : Type)
local notation "Vk" => (cirClosedEnergyGraph ν rate μk : Type)
local notation "Sj" => cirClosedEnergyGraph_component ν rate μj 0
local notation "Sk" => cirClosedEnergyGraph_component ν rate μk 0
local notation "P" => cirClosedEnergyGraph_changeCenter ν₀ hr j k heavy
local notation "W" => cirPriceShiftWeight j (k-j)
local notation "R" => cirClosedEnergyGraph_mulPrice hν hr j heavy W (contDiff_cirPriceShiftWeight j (k-j))
  (norm_cirPriceShiftWeight_le j (k-j)) (norm_deriv_cirPriceShiftWeight_le j (k-j))

/-- The target test is transferred back and multiplied by its weight
ratio. This is the actual adjoint for the spatial pivot pairing. -/
noncomputable def cirEnergyGraph_changeCenterTestAdjoint : Vk →L[ℝ] Vj :=
  (R).comp (cirClosedEnergyGraph_changeCenter ν₀ hr k j heavy)

/-- A dual load transfers by evaluating it against the adjoint test. -/
noncomputable def cirEnergyGraph_changeCenterDual : (Vj →L[ℝ] ℝ) →L[ℝ] (Vk →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Vk Vj ℝ).flip (cirEnergyGraph_changeCenterTestAdjoint hν hr j k heavy)

/-- The Hilbert pivot mass intertwines the weight change on states and
its test-induced change on dual loads. -/
theorem cirEnergyGraph_changeCenter_hilbertPivotMass :
    (hilbertPivotMass Sk).comp P = (cirEnergyGraph_changeCenterDual hν hr j k heavy).comp (hilbertPivotMass Sj) := by
  ext u v : 2
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  let v' := cirClosedEnergyGraph_changeCenter ν₀ hr k j heavy v
  change (hilbertPivotMass Sk) (P u) v = (hilbertPivotMass Sj) u (R v')
  simp only [hilbertPivotMass_apply,L2.inner_def,Real.inner_apply]
  have he : (∫ z, Sk (P u) z*Sk v z ∂μk) = ∫ z, Sj u z*Sk v z ∂μk := by
    apply integral_congr_ae
    exact (cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr j k heavy 0 u).mono fun z hz =>
      congrArg (· * Sk v z) hz
  have hv : Sj (R v') =ᵐ[μj] fun z => W z.1*Sk v z := by
    have hb := (cirClosedEnergyGraph_mulPrice_component_ae hν hr j heavy W (contDiff_cirPriceShiftWeight j (k-j))
      (norm_cirPriceShiftWeight_le j (k-j)) (norm_deriv_cirPriceShiftWeight_le j (k-j)) v') 0
    filter_upwards [hb,cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr k j heavy 0 v] with z h₀ h₁
    change Sj (R v') z = W z.1*Sj v' z at h₀
    exact h₀.trans (congrArg (W z.1 * ·) h₁)
  calc
    _ = ∫ z, Sj u z*Sk v z ∂μk := he
    _ = ∫ z, W z.1*(Sj u z*Sk v z) ∂μj := cirEnergy_integral_changeCenter ν₀ hr j k heavy _
    _ = _ := integral_congr_ae (hv.mono fun z hx => by rw [hx]; ring)

end DufetelleMath.MathematicalFinance
