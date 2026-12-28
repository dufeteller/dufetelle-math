/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceLocalization

/-! Change of localization of the scalar price pivot. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

namespace DufetelleMath.MathematicalFinance


/-- The spatial weight used in every scalar localization. -/
noncomputable abbrev cirScalarPriceWeight (j : ℤ) := cirPriceBandWeight (j : ℝ)

theorem continuous_cirScalarPriceWeight (j : ℤ) : Continuous (cirScalarPriceWeight j) := by
  unfold cirScalarPriceWeight cirPriceBandWeight
  fun_prop

theorem cirScalarPriceWeight_pos (j : ℤ) (x : ℝ) : 0 < cirScalarPriceWeight j x := Real.exp_pos _

local notation "w" => cirScalarPriceWeight
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ w j)
local notation "H[" j "]" => (Lp ℝ 2 (μ[j]) : Type)

private theorem weight_change_le (j k : ℤ) : μ[k] ≤ ENNReal.ofReal (Real.exp |(j : ℝ)-(k : ℝ)|) • μ[j] := by
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  refine ae_of_all _ fun x => ?_
  change ENNReal.ofReal (w k x) ≤ ENNReal.ofReal (Real.exp |(j : ℝ)-(k : ℝ)|)*ENNReal.ofReal (w j x)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he : w k x = w j (x+((j : ℝ)-(k : ℝ))) := by
    change Real.exp (-Real.sqrt (1+(x-(k : ℝ))^2)) =
      Real.exp (-Real.sqrt (1+(x+((j : ℝ)-(k : ℝ))-(j : ℝ))^2))
    rw [show x+((j : ℝ)-(k : ℝ))-(j : ℝ) = x-(k : ℝ) from by ring]
  rw [he]
  exact cirPriceBandWeight_translate_le j x ((j : ℝ)-(k : ℝ))

/-- The same price pivot field under a shifted weight. -/
noncomputable def cirScalarPricePivot_changeCenter (j k : ℤ) : H[j] →L[ℝ] H[k] :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (weight_change_le j k)

/-- Changing the weight does not change the ordinary Lebesgue representative. -/
theorem cirScalarPricePivot_changeCenter_ae (j k : ℤ) (u : H[j]) :
    cirScalarPricePivot_changeCenter j k u =ᵐ[volume] u := by
  have ha : volume ≪ μ[k] := withDensity_absolutelyContinuous' (hw k).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp k x)).ne')
  exact ha.ae_eq (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (weight_change_le j k) u)

end DufetelleMath.MathematicalFinance
