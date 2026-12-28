/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceAdjointGraph
import DufetelleMath.MathematicalFinance.CIRPriceShiftMoments

/-! Price multiplication and the adjoint shift on the gamma-centered graph. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => cirCenteredGraphSubmodule hν hr j heavy
local notation "μx" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)

/-- Multiplication by a bounded smooth price profile passes through the
original gamma marginal. -/
theorem cirClosedEnergyMarginal_mulPrice_ae
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B D : ℝ}
    (hB : ∀ x, ‖b x‖ ≤ B) (hD : ∀ x, ‖deriv b x‖ ≤ D) (u : cirClosedEnergyGraph ν rate μ) :
    cirClosedEnergyMarginal hν hr j heavy (cirClosedEnergyGraph_mulPrice hν hr j heavy b hb hB hD u) =ᵐ[μx]
      fun x => b x*cirClosedEnergyMarginal hν hr j heavy u x := by
  let w := cirClosedEnergyGraph_mulPrice hν hr j heavy b hb hB hD u
  let G := cirClosedEnergyGraph_component ν rate μ 0
  let γ := gammaMeasure ν rate
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let E := cirClosedEnergyMarginal hν hr j heavy
  have hAC : Measure.prod μx γ ≪ μ := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j heavy)
  have hw : G w =ᵐ[μ] fun z => b z.1*G u z :=
    cirClosedEnergyGraph_mulPrice_component_ae hν hr j heavy b hb hB hD u 0
  filter_upwards [cirClosedEnergyMarginal_ae hν hr j heavy w,cirClosedEnergyMarginal_ae hν hr j heavy u,
    Measure.ae_ae_of_ae_prod (hAC.ae_le hw)] with x h₀ h₁ h₂
  change E w x = _ at h₀
  change E u x = _ at h₁
  rw [h₀,h₁,← integral_const_mul]
  exact integral_congr_ae h₂

/-- Multiplication by a price profile also acts on the centered graph. -/
noncomputable def cirCenteredGraph_mulPrice
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B D : ℝ}
    (hB : ∀ x, ‖b x‖ ≤ B) (hD : ∀ x, ‖deriv b x‖ ≤ D) : V →L[ℝ] V := by
  let E := cirClosedEnergyMarginal hν hr j heavy
  let P := cirClosedEnergyGraph_mulPrice hν hr j heavy b hb hB hD
  refine (P.comp (Submodule.subtypeL V)).codRestrict V fun u => ?_
  change E (P u.val) = 0
  have h₀ : E u.val = 0 := u.prop
  apply Lp.ext
  have h := cirClosedEnergyMarginal_mulPrice_ae hν hr j heavy b hb hB hD u.val
  change E (P u.val) =ᵐ[μx] fun x => b x*E u.val x at h
  rw [h₀] at h
  exact h.trans (by
    filter_upwards [Lp.coeFn_zero ℝ 2 μx] with x hx
    rw [hx,Pi.zero_apply,mul_zero])

/-- The adjoint price shift preserves zero original gamma marginal. -/
noncomputable def cirCenteredGraph_priceShiftAdjoint (h : ℝ) : V →L[ℝ] V :=
  (cirCenteredGraph_mulPrice hν hr j heavy (cirPriceShiftWeight j h)
    (contDiff_cirPriceShiftWeight j h)
    (norm_cirPriceShiftWeight_le j h)
    (norm_deriv_cirPriceShiftWeight_le j h)).comp (cirCenteredGraph_priceShift hν hr j (-h) heavy)

/-- Precomposition with the centered adjoint test map transports dual sources. -/
noncomputable def cirCenteredGraph_priceShiftDual (h : ℝ) :
    (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ V V ℝ).flip (cirCenteredGraph_priceShiftAdjoint hν hr j heavy h)

/-- Centered graph translations commute with the pivot mass and the centered dual shift. -/
theorem cirCenteredGraphMass_comp_cirPriceShift (h : ℝ) :
    (cirCenteredGraphMass hν hr j heavy).comp (cirCenteredGraph_priceShift hν hr j h heavy) =
      (cirCenteredGraph_priceShiftDual hν hr j heavy h).comp (cirCenteredGraphMass hν hr j heavy) := by
  ext u v : 2
  exact hilbertPivotMass_cirPriceShift hν hr j h heavy u.val v.val

end

end DufetelleMath.MathematicalFinance
