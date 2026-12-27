/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredGraphProbability

/-! The original gamma marginal on the fixed CIR value pivot. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirTimePivotMarginalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTimePivotMarginalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "γ" => gammaMeasure ν rate
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "W" => (Lp ℝ 2 w : Type)

/-- The factor-marginal map extends to the fixed value pivot at both
stationary weights, using the original gamma law. -/
noncomputable def cirEnergyPivotMarginal : H →L[ℝ] W := by
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  have hμ : (w).prod γ ≤ (1 : ℝ≥0∞) • μe := by simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  exact (productL2Mean w γ).comp (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ)

/-- This pivot extension is exactly averaging over the original factor law. -/
theorem cirEnergyPivotMarginal_ae (f : H) :
    cirEnergyPivotMarginal hν hr j heavy f =ᵐ[w] fun x => ∫ y, f (x,y) ∂γ := by
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  have hμ : (w).prod γ ≤ (1 : ℝ≥0∞) • μe := by simpa only [one_smul] using cirLightMeasure_le hν hr j heavy
  let r := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hμ
  refine (productL2Mean_ae w γ (r f)).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ f)] with x hx
  exact integral_congr_ae hx

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "M" => cirEnergyPivotMarginal hν hr j heavy

/-- The value-pivot marginal agrees with the marginal on the closed
graph state. -/
theorem cirEnergyPivotMarginal_comp_state : (M).comp S = cirClosedEnergyMarginal hν hr j heavy := by
  ext u : 1
  apply Lp.ext
  exact (cirEnergyPivotMarginal_ae hν hr j heavy (S u)).trans (cirClosedEnergyMarginal_ae hν hr j heavy u).symm

end DufetelleMath.MathematicalFinance
