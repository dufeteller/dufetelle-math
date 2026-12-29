/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFluxFreeze
import DufetelleMath.MathematicalFinance.CIRMovingJetResolution
import DufetelleMath.MathematicalFinance.CIRMovingConstantTest

/-! Identify the light diagonal, projected physical deviation and the two components of the moving load. -/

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
variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r) (d : Icc (0:ℝ) T → CIRMovingDriftAt B)
  (hT : 0 ≤ T) (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "J" => hilbertPivotMass S
local notation "G" => zeroTraceTimeGraph (μ:=τ) J 0
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false
local notation "A" => cirMovingLightDiagonal hν hr j s d hT'
local notation "D" => cirMovingFluxPath (a₀:=a₀) (a₁:=a₁) (r:=r) (ξ:=ξ) hν hr j false d
local notation "Dev" => cirMovingPhysicalDeviation hν hr j s hT'
local notation "hb[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr
  (s t) (t).2.1 ((t).2.2.trans hT')).2.2.2
local notation "Bal[" t "]" => IsCIRMovingRankBalance hν hr j (s t) ξ (d t) (t:ℝ) hb[t]

/-- The diagonal light equation has precisely the signed load in the two
corrected test coordinates with feedback from the projected deviation. -/
theorem cirMovingLightDiagonal_balance (t : Θ) (x : V) (w : Y) (f : H × H)
    (h : w + A t x = D t f) : Bal[t] x (Dev t x) w f := by
  intro v
  have he := congrArg (fun y : Y => y v) h
  change w v + ((cirMovingLocalForm hν hr j false (s t) ξ (d t) (R-L*t) x v +
      L/2*P x v) - cirMovingFullLightRank hν hr j s d hT' t x v) =
    cirMovingFluxLoad hν hr j false (d t) (R-L*t) f v at he
  rw [cirMovingFullLightRank_apply, cirMovingFluxLoad_apply,
    cirMovingFactorCorrection_light_zero hν hr j,add_zero,← add_sub_assoc,← add_assoc] at he
  exact he

end DufetelleMath.MathematicalFinance
