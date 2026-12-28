/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCurrentRestriction
import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterMass
import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterScore

/-! Adjoint tests on different price bands of the moving problem.
The coefficient of the horizontal test contains exactly the logarithmic
derivative of the band density. -/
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

/-- The drift and covariance are physical coefficients. Only the test
score changes with the price band. -/
structure CIRMovingRelatedDrifts (j k : ℤ) (d e : CIRMovingDriftAt B) : Prop where
  drift : ∀ x, d.D x = e.D x
  cross : ∀ x, d.c x = e.c x
  score : ∀ x, d.score x = e.score x + cirPriceBandScore j x - cirPriceBandScore k x

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) b)] in
include hν hr in
theorem cirMovingCenter_inner
    (f g : H[j]) (a c : H[k]) (hf : a =ᵐ[μ[j]] f) (hg : g =ᵐ[μ[j]] fun z => W z.1*c z) :
    inner ℝ a c = inner ℝ f g := by
  rw [L2.inner_def,L2.inner_def,cirEnergy_integral_changeCenter ν₀ hr (j:ℝ) (k:ℝ) b]
  apply integral_congr_ae
  filter_upwards [hf,hg] with z h h'
  rw [Real.inner_apply,Real.inner_apply,h,h']
  ring

local notation "backCo[" i "]" => cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr (k:ℝ) (j:ℝ) b i
local notation "testCo[" w "," i "]" => cirClosedEnergyGraph_mulPrice_component_ae hν hr (j:ℝ) b W
  (contDiff_cirPriceShiftWeight j ((k:ℝ)-j)) (norm_cirPriceShiftWeight_le j ((k:ℝ)-j))
  (norm_deriv_cirPriceShiftWeight_le j ((k:ℝ)-j))
  (cirClosedEnergyGraph_changeCenter ν₀ hr (k:ℝ) (j:ℝ) b w) i

theorem cirMovingCenterTest_state (v : V[k]) :
    S[j] (Q v) =ᵐ[μ[j]] fun z => W z.1*S[k] v z := by
  filter_upwards [testCo[v,0],backCo[0] v] with z h h'
  exact h.trans (congrArg (W z.1 * ·) h')

theorem cirMovingCenterTest_factor (v : V[k]) :
    Y[j] (Q v) =ᵐ[μ[j]] fun z => W z.1*Y[k] v z := by
  filter_upwards [testCo[v,2],backCo[2] v] with z h h'
  exact h.trans (congrArg (W z.1 * ·) h')

theorem cirMovingCenterTest_price (v : V[k]) :
    X[j] (Q v) =ᵐ[μ[j]] fun z => W z.1*X[k] v z+
      deriv W z.1*Real.sqrt (rate*z.2/ν)*S[k] v z := by
  filter_upwards [testCo[v,1],backCo[1] v,backCo[0] v] with z h h' hs
  exact h.trans (by rw [h',hs]; rfl)

end DufetelleMath.MathematicalFinance
