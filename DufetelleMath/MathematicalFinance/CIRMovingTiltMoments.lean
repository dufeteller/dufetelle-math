/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTiltCoordinates
import DufetelleMath.MathematicalFinance.CIRTimeFactorMomentCenters

/-! Identification of the moving rank observations with the original
gamma moments of the inverse-tilted graph field. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ) (heavy : Bool)
  (α : ℝ) (ha : 0 ≤ α)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "D" => cirPivotInverseTilt hν (rate := rate) (j : ℝ) heavy α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr (j : ℝ) heavy α ha
local notation "γ" => gammaMeasure ν rate
local notation "Q" => cirMovingRankObservation hν hr (j : ℝ) heavy α ha
local notation "P" => cirMovingStateMoment hν hr (j : ℝ) heavy α ha
local notation "p" => (cirGammaFactorMoment_memLp hν hr).1
local notation "q" => (cirGammaFactorMoment_memLp hν hr).2

theorem cirMovingRankObservation_inverseTilt (f : H) :
    Q f = cirPivotFactorPairing hν hr (j : ℝ) heavy q (D f) := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  have hAC := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr (j : ℝ) heavy)
  have he := Measure.ae_ae_of_ae_prod (hAC.ae_le (cirPivotInverseTilt_ae hν (j : ℝ) heavy α ha f))
  have hm := memLp_cirMovingRankProfile_light (zero_lt_one.trans hν) hr (-α) (by linarith)
  apply Lp.ext
  filter_upwards [cirPivotFactorPairing_ae hν hr heavy j hm f,
    cirPivotFactorPairing_ae hν hr heavy j q (D f),he] with x hx hy h
  change cirPivotFactorPairing hν hr (j : ℝ) heavy hm f x = _
  rw [hx,hy]
  apply integral_congr_ae
  filter_upwards [h] with y hxy
  change D f (x,y) = Real.exp ((-α/2)*y)*f (x,y) at hxy
  rw [hxy]
  unfold cirMovingRankProfile
  rw [show -α*y/2 = -α/2*y by ring]
  ring

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

theorem cirMovingStateMoment_inverseTilt (u : V) :
    P (S u) = cirClosedEnergyFactorMoment hν hr (j : ℝ) heavy p 0 (T u) := by
  change _ = cirPivotFactorPairing hν hr (j : ℝ) heavy p (S (T u))
  rw [cirEnergyGraph_inverseTilt_state hν hr (j : ℝ) heavy α ha u]
  rfl

theorem cirMovingRankObservation_horizontal (u : V) :
    Q (X u) = cirClosedEnergyFactorMoment hν hr (j : ℝ) heavy q 1 (T u) := by
  change _ = cirPivotFactorPairing hν hr (j : ℝ) heavy q (X (T u))
  rw [cirEnergyGraph_inverseTilt_horizontal hν hr (j : ℝ) heavy α ha u]
  exact cirMovingRankObservation_inverseTilt hν hr j heavy α ha (X u)

end DufetelleMath.MathematicalFinance
