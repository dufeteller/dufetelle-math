/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLocalForm
import DufetelleMath.MathematicalFinance.CIRHeavyLightEvolutionTests

/-! Division of the weak tests by the heavy density transfers the
corrected horizontal and vertical coordinates and the Hardy mass. -/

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

omit [IsLocallyFiniteMeasure (μ[false])] [IsLocallyFiniteMeasure (μ[true])] in
include hν hr in
theorem cirMovingWeight_le : μ[false] ≤ (1 : ℝ≥0∞) • μ[true] := by
  rw [cirLightEnergyMeasure_eq_prod,one_smul]
  exact cirLightMeasure_le hν hr j true

omit [IsLocallyFiniteMeasure (μ[false])] [IsLocallyFiniteMeasure (μ[true])] in
include hν hr in
theorem cirMovingWeight_ac : μ[false] ≪ μ[true] := by
  apply Measure.absolutelyContinuous_of_le
  simpa only [one_smul] using cirMovingWeight_le hν hr j

omit [IsLocallyFiniteMeasure (μ[false])] [IsLocallyFiniteMeasure (μ[true])] in
include hν hr in
theorem cirMovingWeight_inner (f g : H[false]) (a b : H[true])
    (hf : f =ᵐ[μ[false]] a) (hg : g =ᵐ[μ[false]] fun z => (1+z.2) * b z) :
    inner ℝ f g = inner ℝ a b := by
  let p (z : ℝ × ℝ) := a z * ((1+z.2)*b z)
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ z, p z ∂μ[false] := by
      apply integral_congr_ae
      filter_upwards [hf,hg] with z h h'
      rw [Real.inner_apply,h,h']
    _ = ∫ z, p z/(1+z.2) ∂μ[true] := (cirHeavyEnergy_integral_div_weight hν hr j p).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j true] with z hz
      rw [Real.inner_apply]
      dsimp only [p]
      field_simp

include hν hr in
theorem cirMovingDividedTest_state (v : cirInteriorTests) :
    S[false] (T₀[v]) =ᵐ[μ[false]] fun z => (1+z.2)*S[true] (T₁[v]) z := by
  filter_upwards [cirClosedEnergyGraph_component_on_test ν rate (μ[false]) 0 v,
    (cirMovingWeight_ac hν hr j).ae_le (cirClosedEnergyGraph_component_on_test ν rate
      (μ[true]) 0 (cirHeavyDividedInteriorTest v)),
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false] with z h₀ h₁ hz
  change S[false] (T₀[v]) z = v.val z at h₀
  change S[true] (T₁[v]) z = v.val z/(1+z.2) at h₁
  rw [h₀,h₁,mul_div_cancel₀ _ (by positivity)]

theorem cirMovingDividedTest_mass (v : cirInteriorTests) :
    M[false] (T₀[v]) =ᵐ[μ[false]] fun z => (1+z.2)*M[true] (T₁[v]) z := by
  filter_upwards [cirMovingDividedTest_state hν hr j v,
    cirClosedEnergyGraph_hardyMul_ae hν hr j false false (T₀[v]),
    (cirMovingWeight_ac hν hr j).ae_le
      (cirClosedEnergyGraph_hardyMul_ae hν hr j true false (T₁[v]))] with z hs h₀ h₁
  change M[false] (T₀[v]) z = Real.sqrt z.2 * S[false] (T₀[v]) z at h₀
  change M[true] (T₁[v]) z = Real.sqrt z.2 * S[true] (T₁[v]) z at h₁
  rw [h₀,h₁,hs]
  ring

end DufetelleMath.MathematicalFinance
