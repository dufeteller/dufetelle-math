/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterState
import DufetelleMath.MathematicalFinance.CIRRankDataValues

/-! Transport of the two damped gamma moments with respect to the
original law, as Lebesgue classes on the price line. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℤ)
  (b : Bool) [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) b)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i:ℝ) b
local notation "H[" i "]" => (Lp ℝ 2 (μ[i]) : Type)
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate (μ[i]) : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate (μ[i]) 0
local notation "X[" i "]" => cirClosedEnergyGraph_component ν rate (μ[i]) 1
local notation "Y[" i "]" => cirClosedEnergyGraph_component ν rate (μ[i]) 2
local notation "M[" i "]" => cirClosedEnergyGraph_hardyMul hν hr (i:ℝ) b false
local notation "P" => cirClosedEnergyGraph_changeCenter ν₀ hr (j:ℝ) (k:ℝ) b
local notation "Q" => cirEnergyGraph_changeCenterTestAdjoint hν hr (j:ℝ) (k:ℝ) b
local notation "W" => cirPriceShiftWeight (j:ℝ) ((k:ℝ)-j)
local notation "ac" => Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr (k:ℝ) (j:ℝ) b)
local notation "co" => cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr (j:ℝ) (k:ℝ) b

local notation "A" => cirEnergyPivot_changeCenter ν₀ hr b j k
local notation "F[" i "]" => cirClosedEnergyGraph_component ν rate (μ[i])

theorem cirMovingCenter_component (l : Fin 3) (u : V[j]) :
    A (F[j] l u) = F[k] l (P u) := by
  apply Lp.ext
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (cirEnergyMeasure_center_le ν₀ hr (j:ℝ) (k:ℝ) b) (F[j] l u)).trans (co l u).symm

variable (α : ℝ) (ha : 0 ≤ α)
local notation "R[" i "]" => cirMovingRankObservation hν hr (i:ℝ) b α ha
local notation "D[" i "]" => cirMovingStateMoment hν hr (i:ℝ) b α ha
local notation "T[" i "]" => cirEnergyGraph_inverseTilt hν hr (i:ℝ) b α ha

theorem cirMovingRankObservation_changeCenter (u : V[j]) :
    R[k] (X[k] (P u)) =ᵐ[volume] R[j] (X[j] u) :=
  cirPivotFactorPairing_changeCenter_of_eq_ae hν hr b j k
    (memLp_cirMovingRankProfile_light ν₀ hr (-α) (by linarith)) _ _
    (cirMovingCenter_component hν hr j k b 1 u)

theorem cirMovingStateMoment_changeCenter (u : V[j]) :
    D[k] (S[k] (P u)) =ᵐ[volume] D[j] (S[j] u) := by
  have he := cirMovingCenter_component hν hr j k b 0 (T[j] u)
  rw [← cirMovingCenter_inverseTilt,cirEnergyGraph_inverseTilt_state,
    cirEnergyGraph_inverseTilt_state] at he
  exact cirPivotFactorPairing_changeCenter_of_eq_ae hν hr b j k
    (cirGammaFactorMoment_memLp hν hr).1 _ _ he

end DufetelleMath.MathematicalFinance
