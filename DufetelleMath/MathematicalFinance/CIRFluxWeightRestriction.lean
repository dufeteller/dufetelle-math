/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformFluxPriceSpace
import DufetelleMath.MathematicalFinance.CIREnergyWeightRestriction

/-! Compatibility of normalized physical fluxes at the two stationary CIR weights. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H₀" => (Lp ℝ 2 μ₀ : Type)
local notation "H₁" => (Lp ℝ 2 μ₁ : Type)
local notation "F₀" => (Lp (H₀ × H₀) 2 τ : Type)
local notation "F₁" => (Lp (H₁ × H₁) 2 τ : Type)

include hν hr in
private theorem light_flux_weight_le : μ₀ ≤ (1 : ℝ≥0∞) • μ₁ := by
  rw [cirLightEnergyMeasure_eq_prod,one_smul]
  exact cirLightMeasure_le hν hr j true

local notation "R" => Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top (light_flux_weight_le hν hr j)

/-- The normalized horizontal and vertical flux components restrict
from the heavy weight to the light weight by the same pivot contraction. -/
noncomputable def cirBochnerFluxData_restrictHeavy : F₁ →L[ℝ] F₀ :=
  ((R).prodMap R).compLpL 2 τ

/-- Restriction in the two coordinates preserves their underlying physical fields. -/
theorem cirBochnerFluxData_restrictHeavy_ae (f : F₁) :
    ∀ᵐ t ∂τ, ((cirBochnerFluxData_restrictHeavy hν hr j f) t).1 =ᵐ[μ₀] (f t).1 ∧
      ((cirBochnerFluxData_restrictHeavy hν hr j f) t).2 =ᵐ[μ₀] (f t).2 := by
  filter_upwards [((R).prodMap R).coeFn_compLpL f] with t ht
  change (cirBochnerFluxData_restrictHeavy hν hr j f) t = (R (f t).1,R (f t).2) at ht
  rw [ht]
  exact ⟨Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (light_flux_weight_le hν hr j) (f t).1,
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (light_flux_weight_le hν hr j) (f t).2⟩

/-- The heavy-to-light map is contractive uniformly in center and time. -/
theorem norm_cirBochnerFluxData_restrictHeavy_le : ‖cirBochnerFluxData_restrictHeavy (T := T) hν hr j‖ ≤ 1 := by
  have hR : ‖(R : H₁ →L[ℝ] H₀)‖ ≤ 1 := by
    simpa only [ENNReal.toReal_one,Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) ENNReal.one_ne_top (light_flux_weight_le hν hr j))
  have hP : ‖(R).prodMap R‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    change max ‖R u.1‖ ‖R u.2‖ ≤ 1*‖u‖
    rw [one_mul]
    exact max_le (((R).le_of_opNorm_le hR u.1).trans (by simpa only [one_mul] using norm_fst_le u))
      (((R).le_of_opNorm_le hR u.2).trans (by simpa only [one_mul] using norm_snd_le u))
  exact (ContinuousLinearMap.norm_compLpL_le (μ := τ) (p := 2) ((R).prodMap R)).trans hP

end DufetelleMath.MathematicalFinance
