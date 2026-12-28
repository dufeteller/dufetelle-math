/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarPricePivotCenters
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure

/-! Spatial constants belong to the same uniform scalar price space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)

/-- A common finite price localization mass obtained from the exponential envelope. -/
noncomputable def cirUniformScalarPriceMass : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp 1)*∑' j : ℤ, ENNReal.ofReal (Real.exp (-|(j : ℝ)|))

theorem cirUniformScalarPriceMass_ne_top : cirUniformScalarPriceMass ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top summable_cirPriceBandEnvelope.tsum_ofReal_lt_top.ne

/-- The measure of every price weight is bounded by the same finite mass. -/
theorem cirScalarPriceWeight_univ_le (j : ℤ) : μ[j] univ ≤ cirUniformScalarPriceMass := by
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have he (k : ℤ) : (∫⁻ _ : ℝ in Ico (k : ℝ) ((k : ℝ)+1), (1 : ℝ≥0∞)) ≤ 1 := by
    rw [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ico,
      add_sub_cancel_left,ENNReal.ofReal_one]
  have h := lintegral_cirPriceBandWeight_le_of_unit_band_bound (fun _ => 1) 1 he j
  simpa only [mul_one, Function.comp_apply, cirUniformScalarPriceMass, cirScalarPriceWeight] using h

theorem cirScalarPriceWeight_finite (j : ℤ) : IsFiniteMeasure (μ[j]) :=
  ⟨(cirScalarPriceWeight_univ_le j).trans_lt (lt_top_iff_ne_top.mpr cirUniformScalarPriceMass_ne_top)⟩

end DufetelleMath.MathematicalFinance
