/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterTest

/-! Compensation of the price score and preservation of the factor
score, including the moving exponential weight. -/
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

local notation "U[" i "," d "]" => cirMovingPriceCorrection hν hr (i:ℝ) b d
local notation "Z[" i "]" => cirMovingFactorCorrection hν hr (i:ℝ) b
local notation "G[" i "," a "]" => cirMovingClosedVerticalGradient hν hr (i:ℝ) b a

private theorem score_transfer (j k x w m v p q : ℝ)
    (h : p = q + cirPriceBandScore j x - cirPriceBandScore k x) :
    let l := cirPriceShiftWeight j (k-j)
    l x*w+deriv l x*m*v+p*m*(l x*v) = l x*(w+q*m*v) := by
  intro l
  have he := cirChangeCenter_testDerivative j k x (cirPriceBandScore k x-q) (m*v) w
  dsimp only at he
  subst p
  dsimp only [l]
  linarith only [he]

theorem cirMovingCenterTest_horizontal {d e : CIRMovingDriftAt B}
    (hd : CIRMovingRelatedDrifts j k d e) (v : V[k]) :
    (X[j] (Q v) + U[j,d] (Q v) : H[j]) =ᵐ[μ[j]]
      fun z => W z.1*(X[k] v + U[k,e] v : H[k]) z := by
  filter_upwards [cirMovingCenterTest_price hν hr j k b v,
    cirMovingCenterTest_state hν hr j k b v,
    Lp.coeFn_add (X[j] (Q v)) (U[j,d] (Q v)),(ac).ae_le (Lp.coeFn_add (X[k] v) (U[k,e] v)),
    cirMovingPriceCorrection_ae hν hr (j:ℝ) b d (Q v),
    (ac).ae_le (cirMovingPriceCorrection_ae hν hr (k:ℝ) b e v)] with z hx hs h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.add_apply,Pi.add_apply,h₃,h₄,hs,hx]
  exact score_transfer _ _ _ _ _ _ _ _ (hd.score z.1)

theorem cirMovingCenterTest_vertical (α : ℝ) (v : V[k]) :
    (G[j,-α] (Q v) + Z[j] (Q v) : H[j]) =ᵐ[μ[j]]
      fun z => W z.1*(G[k,-α] v + Z[k] v : H[k]) z := by
  filter_upwards [cirMovingCenterTest_factor hν hr j k b v,
    cirMovingCenterTest_state hν hr j k b v,
    Lp.coeFn_add (G[j,-α] (Q v)) (Z[j] (Q v)),(ac).ae_le (Lp.coeFn_add (G[k,-α] v) (Z[k] v)),
    cirMovingClosedVerticalGradient_ae hν hr (j:ℝ) b (-α) (Q v),
    (ac).ae_le (cirMovingClosedVerticalGradient_ae hν hr (k:ℝ) b (-α) v),
    cirMovingFactorCorrection_ae hν hr (j:ℝ) b (Q v),
    (ac).ae_le (cirMovingFactorCorrection_ae hν hr (k:ℝ) b v)]
    with z hy hs h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,h₂,Pi.add_apply,Pi.add_apply,h₃,h₄,h₅,h₆,hs,hy]
  ring

end DufetelleMath.MathematicalFinance
