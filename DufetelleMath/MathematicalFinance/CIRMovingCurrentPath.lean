/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPricePath

/-! Continuity of the affine price current on fixed states and of
the test corrections in operator norm. -/

open MeasureTheory TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
  {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
  {s : ι → CIRMovingSurfaceAt a₀ a₁ r} {d : ι → CIRMovingDriftAt B}

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "I" => cirClosedEnergyGraph_hardyMul hν hr j heavy true

omit [FirstCountableTopology ι] in
theorem continuous_cirMovingClosedVerticalGradient {α : ι → ℝ} (hα : Continuous α) :
    Continuous (fun t => cirMovingClosedVerticalGradient hν hr j heavy (α t)) :=
  (continuous_const (y := Y)).sub ((hα.div_const 2).smul (continuous_const (y := M)))

omit [FirstCountableTopology ι] in
theorem continuous_cirMovingPriceCorrection (h : HasCIRMovingPricePath s d) (t₀ : ι) :
    Continuous (fun t => cirMovingPriceCorrection hν hr j heavy (d t)) := by
  refine (continuous_const (y := cirMovingPriceCorrection hν hr j heavy (d t₀))).congr ?_
  intro t
  ext u : 1
  apply Lp.ext
  exact (cirMovingPriceCorrection_ae hν hr j heavy (d t₀) u).trans
    (by rw [h.score t₀ t]; exact (cirMovingPriceCorrection_ae hν hr j heavy (d t) u).symm)

theorem continuous_cirMovingAffineDrift_apply (h : HasCIRMovingPricePath s d) (u : V) :
    Continuous (fun t => cirMovingAffineDrift hν hr j heavy (d t) u) := by
  have hp := continuous_cirMovingPriceMap_apply μ (fun t x => ν*(d t).c x)
    (fun t => measurable_const.mul (d t).smooth_c.continuous.measurable)
    (fun t => (d t).affine_constant_bound hν)
    (fun x => continuous_const.mul (h.transport x)) (continuous_const (y := I u))
  have hq := continuous_cirMovingPriceMap_apply μ
    (fun t x => rate/ν*(d t).D x - rate*(d t).c x)
    (fun t => (measurable_const.mul (d t).smooth_D.continuous.measurable).sub
      (measurable_const.mul (d t).smooth_c.continuous.measurable))
    (fun t => (d t).affine_linear_bound hν hr)
    (fun x => (continuous_const.mul (h.drift x)).sub
      (continuous_const.mul (h.transport x))) (continuous_const (y := M u))
  exact (continuous_const (y := (Real.sqrt (rate/ν))⁻¹)).smul (hp.add hq)

end DufetelleMath.MathematicalFinance
