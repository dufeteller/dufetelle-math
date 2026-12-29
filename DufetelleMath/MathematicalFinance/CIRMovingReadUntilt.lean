/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGammaTest
import DufetelleMath.MathematicalFinance.CIRMovingTiltCoordinates
import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentTrace

/-! Identify the reversed gamma observation with the physical moment of the inverse-tilted state. -/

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
variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
variable (α : ℝ) (ha : 0 ≤ α)
local notation "D" => cirPivotInverseTilt hν (rate := rate) j heavy α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr j heavy α ha
local notation "G" => cirMovingClosedVerticalGradient hν hr j heavy α
local notation "Z" => cirMovingClosedVerticalGradient hν hr j heavy (-α)

open ProbabilityTheory
local notation "γ" => gammaMeasure ν rate
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Pair" => cirVariableGammaPivotPairing hν hr j heavy

theorem cirMovingRead_inverseTilt {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (u : V) :
    Pair (cirMovingGammaClass hψ ha) (S u) =
      cirClosedEnergyFactorMoment hν hr j heavy hψ 0 (T u) := by
  let k := cirMovingGammaClass hψ ha
  have he : S (T u) =ᵐ[μe] fun z => Real.exp ((-α/2)*z.2) * S u z := by
    rw [cirEnergyGraph_inverseTilt_state]
    exact cirPivotInverseTilt_ae hν j heavy α ha (S u)
  let _ : IsLocallyFiniteMeasure W := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  have hac := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j heavy)
  rw [cirVariableGammaPivotPairing_apply,cirPivotFactorPairing_component]
  apply Lp.ext
  filter_upwards [cirClosedEnergyFactorMoment_ae hν hr j heavy (Lp.memLp k) 0 u,
    cirClosedEnergyFactorMoment_ae hν hr j heavy hψ 0 (T u),
    Measure.ae_ae_of_ae_prod (hac.ae_eq he)] with x h₁ h₂ hx
  exact h₁.trans ((integral_congr_ae (by
    filter_upwards [hx,cirMovingGammaClass_ae hψ ha] with y hy hk
    change S (T u) (x,y) = Real.exp ((-α/2)*y) * S u (x,y) at hy
    change k y = Real.exp (-α*y/2)*ψ y at hk
    rw [hy,hk,show -α*y/2 = -α/2*y by ring]
    ring)).trans h₂.symm)

end DufetelleMath.MathematicalFinance
