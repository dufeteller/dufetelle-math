/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyPivotSqrtFactor
import DufetelleMath.MathematicalFinance.CIRPriceShiftCoefficients
import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyFamily

/-! Spatial transport commutes with the bounded heavy-to-light factor observation. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" j "," b "]" => cirEnergyMeasure ν rate j b
local notation "H[" j "," b "]" => (Lp ℝ 2 μ[j,b] : Type)
local notation "M" => cirHeavyPivotSqrtFactor hν hr

include hν hr in
private theorem sqrtFactor_light_ac_heavy (j : ℝ) : μ[j,false] ≪ μ[j,true] := by
  apply Measure.absolutelyContinuous_of_le
  rw [cirLightEnergyMeasure_eq_prod]
  exact cirLightMeasure_le hν hr j true

/-- The factor-square-root observation commutes with horizontal shifts. -/
theorem cirHeavyPivotSqrtFactor_priceShift (j d : ℝ) :
    (M j).comp (cirPriceShiftLp ν₀ hr j d true) = (cirPriceShiftLp ν₀ hr j d false).comp (M j) := by
  ext u : 1
  apply Lp.ext
  let P₀ := cirPriceShiftLp (E := ℝ) ν₀ hr j d false
  let P₁ := cirPriceShiftLp (E := ℝ) ν₀ hr j d true
  let T (z : ℝ × ℝ) := (z.1+d,z.2)
  have hAC := sqrtFactor_light_ac_heavy hν hr j
  let q := quasiMeasurePreserving_cirPriceShift ν₀ hr j d false
  filter_upwards [cirHeavyPivotSqrtFactor_ae hν hr j (P₁ u),
    cirPriceShiftLp_ae ν₀ hr j d false (M j u),hAC.ae_eq (cirPriceShiftLp_ae ν₀ hr j d true u),
    q.ae_eq_comp (cirHeavyPivotSqrtFactor_ae hν hr j u)] with z h₀ h₁ h₂ h₃
  change M j (P₁ u) z = P₀ (M j u) z
  have h₃' : M j u (T z) = Real.sqrt z.2*u (T z) := h₃
  rw [h₀,h₁,h₂]
  exact h₃'.symm

/-- Changing the price localization center also commutes with the
heavy-to-light observation. -/
theorem cirHeavyPivotSqrtFactor_changeCenter (j k : ℤ) :
    (M (k : ℝ)).comp (cirEnergyPivot_changeCenter ν₀ hr true j k) =
      (cirEnergyPivot_changeCenter ν₀ hr false j k).comp (M (j : ℝ)) := by
  ext u : 1
  apply Lp.ext
  let P₀ := cirEnergyPivot_changeCenter ν₀ hr false j k
  let P₁ := cirEnergyPivot_changeCenter ν₀ hr true j k
  have hAC₀ := sqrtFactor_light_ac_heavy hν hr (k : ℝ)
  have hAC₁ := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr (j : ℝ) (k : ℝ) false)
  have hP₀ : P₀ (M (j : ℝ) u) =ᵐ[μ[(k : ℝ),false]] M (j : ℝ) u :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
      (cirEnergyMeasure_center_le ν₀ hr (j : ℝ) (k : ℝ) false) (M (j : ℝ) u)
  have hP₁ : P₁ u =ᵐ[μ[(k : ℝ),true]] u := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (cirEnergyMeasure_center_le ν₀ hr (j : ℝ) (k : ℝ) true) u
  filter_upwards [cirHeavyPivotSqrtFactor_ae hν hr (k : ℝ) (P₁ u),hP₀,hAC₀.ae_eq hP₁,
    hAC₁.ae_eq (cirHeavyPivotSqrtFactor_ae hν hr (j : ℝ) u)] with z h₀ h₁ h₂ h₃
  change M (k : ℝ) (P₁ u) z = P₀ (M (j : ℝ) u) z
  rw [h₀,h₁,h₂,h₃]

end DufetelleMath.MathematicalFinance
