/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceLocalization
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Weighted price pivots restrict uniformly to their unit price bands. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

/-- The unweighted unit band is uniformly dominated by the smooth price measure at its center. -/
theorem cirUnitPriceBandMeasure_le (j : ℝ) :
    volume.restrict (Icc j (j+1)) ≤
      ENNReal.ofReal (Real.exp (Real.sqrt 2)) • volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j) := by
  let I := Icc j (j+1)
  let C := ENNReal.ofReal (Real.exp (Real.sqrt 2))
  let w := ENNReal.ofReal ∘ cirPriceBandWeight j
  have hw : Measurable w := by unfold w cirPriceBandWeight; fun_prop
  have h (x : ℝ) : I.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) x ≤ (C • w) x := by
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx,Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_one]
      change ENNReal.ofReal 1 ≤ ENNReal.ofReal (Real.exp (Real.sqrt 2))*ENNReal.ofReal (cirPriceBandWeight j x)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      unfold cirPriceBandWeight
      have hx₀ : 0 ≤ x-j := sub_nonneg.mpr hx.1
      have hx₁ : x-j ≤ 1 := by linarith [hx.2]
      have hs := pow_le_pow_left₀ hx₀ hx₁ 2
      have hs' : Real.sqrt (1+(x-j)^2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (Real.sqrt 2 + -Real.sqrt (1+(x-j)^2)) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := Real.exp_add _ _
    · rw [indicator_of_notMem hx]
      exact bot_le
  rw [← withDensity_indicator_one measurableSet_Icc,← withDensity_smul C hw]
  exact withDensity_mono (ae_of_all volume h)

/-- Restrict a weighted square-integrable price function to the unweighted unit-band subtype. -/
noncomputable def cirUnitPriceBandRestriction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (j : ℝ) :
    Lp X 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) →L[ℝ]
      Lp X 2 (volume.comap (Subtype.val : Icc j (j+1) → ℝ)) :=
  let R := Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (cirUnitPriceBandMeasure_le j)
  let h := measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (s := Icc j (j+1)) measurableSet_Icc
  (Lp.compMeasurePreservingₗᵢ ℝ Subtype.val h).toContinuousLinearMap.comp R

/-- The unit-band restriction carries a common operator norm bound. -/
theorem norm_cirUnitPriceBandRestriction_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (j : ℝ) :
    ‖cirUnitPriceBandRestriction (X := X) j‖ ≤ (Real.exp (Real.sqrt 2)) ^ ((1 : ℝ)/2) := by
  let R := Lp.LpToLpOfMeasureLeSMul (E := X) (p := 2) ENNReal.ofReal_ne_top (cirUnitPriceBandMeasure_le j)
  let h := measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (s := Icc j (j+1)) measurableSet_Icc
  let P := Lp.compMeasurePreservingₗᵢ (E := X) (p := 2) ℝ Subtype.val h
  have he : ‖R‖ ≤ (Real.exp (Real.sqrt 2)) ^ ((1 : ℝ)/2) := by
    have hR := Lp.norm_LpToLpOfMeasureLeSMul_le (E := X) (p := 2)
      ENNReal.ofReal_ne_top (cirUnitPriceBandMeasure_le j)
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _),ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] using hR
  calc
    _ ≤ ‖P.toContinuousLinearMap‖*‖R‖ := P.toContinuousLinearMap.opNorm_comp_le R
    _ ≤ 1*‖R‖ := mul_le_mul_of_nonneg_right P.norm_toContinuousLinearMap_le (norm_nonneg R)
    _ ≤ _ := (one_mul _).le.trans he

end DufetelleMath.MathematicalFinance
