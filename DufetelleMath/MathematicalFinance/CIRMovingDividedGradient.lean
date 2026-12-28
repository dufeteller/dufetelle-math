/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingDividedTest

/-! Division of the weak tests cancels the heavy factor score exactly,
including the shifted vertical component. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "H[" b "]" => (Lp ℝ 2 (μ[b]) : Type)
local notation "S[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 0
local notation "X[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 1
local notation "Y[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 2
local notation "M[" b "]" => cirClosedEnergyGraph_hardyMul hν hr j b false
local notation "test[" b "]" => cirInteriorTestOnGraph ν rate (μ[b])
local notation "T₀[" v "]" => test[false] v
local notation "T₁[" v "]" => test[true] (cirHeavyDividedInteriorTest v)

variable (d : CIRMovingDriftAt B) (α : ℝ)
local notation "U[" b "]" => cirMovingPriceCorrection hν hr j b d
local notation "Z[" b "]" => cirMovingClosedVerticalGradient hν hr j b (-α)
local notation "W[" b "]" => cirMovingFactorCorrection hν hr j b
local notation "ac" => cirMovingWeight_ac hν hr j

theorem cirMovingDividedTest_horizontal (v : cirInteriorTests) :
    (X[false] (T₀[v]) + U[false] (T₀[v]) : H[false]) =ᵐ[μ[false]]
      fun z => (1+z.2)*(X[true] (T₁[v]) + U[true] (T₁[v]) : H[true]) z := by
  let g := cirHeavyDividedInteriorTest v
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false,
    cirMovingDividedTest_state hν hr j v,
    Lp.coeFn_add (X[false] (T₀[v])) (U[false] (T₀[v])),
    (ac).ae_le (Lp.coeFn_add (X[true] (T₁[v])) (U[true] (T₁[v]))),
    cirMovingPriceCorrection_ae hν hr j false d (T₀[v]),
    (ac).ae_le (cirMovingPriceCorrection_ae hν hr j true d (T₁[v])),
    cirClosedEnergyGraph_component_on_test ν rate (μ[false]) 1 v,
    (ac).ae_le (cirClosedEnergyGraph_component_on_test ν rate (μ[true]) 1 g)]
      with z hz hs a b c e h₀ h₁
  have hf : ContDiff ℝ ∞ v.val := v.prop.1
  have hx : (1+z.2)*fderiv ℝ g.val z (1,0) = fderiv ℝ v.val z (1,0) :=
    (cirHeavyDividedTest_jet (hf.differentiable (by simp) z) hz).1
  change X[false] (T₀[v]) z = Real.sqrt (rate*z.2/ν)*fderiv ℝ v.val z (1,0) at h₀
  change X[true] (T₁[v]) z = Real.sqrt (rate*z.2/ν)*fderiv ℝ g.val z (1,0) at h₁
  rw [a,b,Pi.add_apply,Pi.add_apply,c,e,h₀,h₁,hs,← hx]
  ring

theorem cirMovingDividedTest_vertical (v : cirInteriorTests) :
    (Z[false] (T₀[v]) + W[false] (T₀[v]) : H[false]) =ᵐ[μ[false]]
      fun z => (1+z.2)*(Z[true] (T₁[v]) + W[true] (T₁[v]) : H[true]) z := by
  let g := cirHeavyDividedInteriorTest v
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false,
    cirMovingDividedTest_state hν hr j v,
    Lp.coeFn_add (Z[false] (T₀[v])) (W[false] (T₀[v])),
    (ac).ae_le (Lp.coeFn_add (Z[true] (T₁[v])) (W[true] (T₁[v]))),
    cirMovingClosedVerticalGradient_ae hν hr j false (-α) (T₀[v]),
    (ac).ae_le (cirMovingClosedVerticalGradient_ae hν hr j true (-α) (T₁[v])),
    cirMovingFactorCorrection_ae hν hr j false (T₀[v]),
    (ac).ae_le (cirMovingFactorCorrection_ae hν hr j true (T₁[v])),
    cirClosedEnergyGraph_component_on_test ν rate (μ[false]) 2 v,
    (ac).ae_le (cirClosedEnergyGraph_component_on_test ν rate (μ[true]) 2 g),
    (ac).ae_le (cirClosedEnergyGraph_component_on_test ν rate (μ[true]) 0 g)]
      with z hz hs a b c e hF hG h₀ h₁ hg
  have hf : ContDiff ℝ ∞ v.val := v.prop.1
  have hy : (1+z.2)*(fderiv ℝ g.val z (0,1)+(1+z.2)⁻¹*g.val z) = fderiv ℝ v.val z (0,1) :=
    (cirHeavyDividedTest_jet (hf.differentiable (by simp) z) hz).2
  change Y[false] (T₀[v]) z = Real.sqrt z.2*fderiv ℝ v.val z (0,1) at h₀
  change Y[true] (T₁[v]) z = Real.sqrt z.2*fderiv ℝ g.val z (0,1) at h₁
  change S[true] (T₁[v]) z = g.val z at hg
  rw [a,b,Pi.add_apply,Pi.add_apply,c,e,hF,hG,h₀,h₁,hs,hg,← hy]
  simp only [Bool.false_eq_true,↓reduceIte]
  ring

end DufetelleMath.MathematicalFinance
