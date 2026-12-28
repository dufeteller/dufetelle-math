/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeightedEnergyGraph
import Foundations.Probability.GammaPowerMoments

/-! Finiteness of both stationary CIR energy measures. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace DufetelleMath.MathematicalFinance

/-- Smooth price localization has finite mass for every band center. -/
theorem cirPriceBandMeasure_finite (j : ℝ) :
    IsFiniteMeasure (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) := by
  apply isFiniteMeasure_withDensity
  have h₀ : (∫⁻ x : ℝ, ENNReal.ofReal (cirPriceBandWeight 0 x)) < ∞ := by
    have hb (k : ℤ) : (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), (1 : ℝ≥0∞)) ≤ 1 := by
      rw [lintegral_const,one_mul,Measure.restrict_apply_univ,Real.volume_Ico,add_sub_cancel_left,ENNReal.ofReal_one]
    simpa only [Int.cast_zero,mul_one] using
      lintegral_cirPriceBandWeight_lt_top_of_unit_band_bound (fun _ => 1) ENNReal.one_lt_top hb 0
  have he (x : ℝ) : cirPriceBandWeight j x = cirPriceBandWeight 0 (x+ -j) := by
    simp [cirPriceBandWeight,sub_eq_add_neg]
  change (∫⁻ x : ℝ, ENNReal.ofReal (cirPriceBandWeight j x)) ≠ ∞
  simp_rw [he]
  rw [lintegral_add_right_eq_self (μ := volume) (fun x => ENNReal.ofReal (cirPriceBandWeight 0 x)) (-j)]
  exact h₀.ne

/-- The factor weight of either stationary CIR pivot has finite mass. -/
theorem cirEnergyMeasure_finite {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) : IsFiniteMeasure (cirEnergyMeasure ν rate j heavy) := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let η := γ.withDensity (ENNReal.ofReal ∘ σ)
  let _ : IsFiniteMeasure w := cirPriceBandMeasure_finite j
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  have hI : Integrable (fun y : ℝ => y) γ := by
    simpa only [Real.rpow_one] using
      (DufetelleMath.Probability.integrable_gammaMeasure_rpow (a := ν) (r := rate) (t := 1) hν hr (by positivity))
  have hσ : Integrable σ γ := by
    cases heavy
    · exact integrable_const 1
    · exact (integrable_const 1).add hI
  let _ : IsFiniteMeasure η := isFiniteMeasure_withDensity_ofReal hσ.2
  change IsFiniteMeasure (w.prod η)
  infer_instance

end DufetelleMath.MathematicalFinance
