/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyFamily
import DufetelleMath.MathematicalFinance.CIREnergyWeightRestriction

/-! Simultaneous restriction of the continuous pivot and the energy state to the light weight. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTimeEnergyRestrictionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTimeEnergyRestrictionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "S₀" => cirClosedEnergyGraph_component ν rate μ₀ 0
local notation "S₁" => cirClosedEnergyGraph_component ν rate μ₁ 0

omit [IsLocallyFiniteMeasure μ₀] [IsLocallyFiniteMeasure μ₁] in
include hν hr in
private theorem light_weight_le_heavy : μ₀ ≤ (1 : ℝ≥0∞) • μ₁ := by
  rw [cirLightEnergyMeasure_eq_prod,one_smul]
  exact cirLightMeasure_le hν hr j true

local notation "Q" => cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top (light_weight_le_heavy hν hr j)
local notation "B" => Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top (light_weight_le_heavy hν hr j)

private theorem cirTimeEnergyWeightRestriction_square : (S₀).comp Q = (B).comp S₁ := by
  ext u : 1
  apply Lp.ext
  exact (cirClosedEnergyGraph_restrictMeasure_component_ae ν rate ENNReal.one_ne_top
    (light_weight_le_heavy hν hr j) 0 u).trans
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (light_weight_le_heavy hν hr j) (S₁ u)).symm

/-- The heavy continuous pivot and heavy Bochner energy state can be
restricted together, retaining the same representative at the light weight. -/
noncomputable def cirTimeEnergy_restrictHeavy (hT : 0 ≤ T) :
    timeContinuousImageGraph hT S₁ →L[ℝ] timeContinuousImageGraph hT S₀ :=
  timeContinuousImageGraphMap hT S₁ S₀ Q B (cirTimeEnergyWeightRestriction_square hν hr j)

/-- Restriction of the continuous heavy trace preserves its representative
in the light measure at every time. -/
theorem cirTimeEnergy_restrictHeavy_pivot_ae (hT : 0 ≤ T)
    (u : timeContinuousImageGraph hT S₁) (t : Icc (0 : ℝ) T) :
    (cirTimeEnergy_restrictHeavy hν hr j hT u).val.1 t =ᵐ[μ₀] u.val.1 t :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (light_weight_le_heavy hν hr j) (u.val.1 t)

/-- In the integrated energy coordinate, restriction is exactly the
Bochner lift of the spatial graph restriction. -/
theorem cirTimeEnergy_restrictHeavy_state (hT : 0 ≤ T) (u : timeContinuousImageGraph hT S₁) :
    (cirTimeEnergy_restrictHeavy hν hr j hT u).val.2 =
      (Q).compLpL 2 (volume.restrict (Ioc 0 T)) u.val.2 := rfl

end DufetelleMath.MathematicalFinance
