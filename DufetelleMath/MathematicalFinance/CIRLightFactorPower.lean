/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure

/-! Square-integrability of polynomial factor weights in the light CIR pivot. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

/-- Every natural power of the absolute factor is square-integrable on
each light price band. -/
theorem memLp_cirLightFactorPower {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (n : ℕ) :
    MemLp (fun z : ℝ × ℝ => |z.2| ^ n) 2 (cirEnergyMeasure ν rate j false) := by
  have hν₀ := zero_lt_one.trans hν
  let W := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let _ : IsFiniteMeasure W := cirPriceBandMeasure_finite j
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν₀ hr
  have hγ : Integrable (fun y : ℝ => (|y| ^ n)^2) γ := by
    have h := DufetelleMath.Probability.integrable_gammaMeasure_rpow hν₀ hr
      (show 0 < ν + (↑(n*2) : ℝ) from add_pos_of_pos_of_nonneg hν₀ (by positivity))
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_pow,pow_mul] using h.norm
  have he : cirEnergyMeasure ν rate j false = W.prod γ := by
    unfold cirEnergyMeasure
    simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_one]
    rw [show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl,withDensity_one]
  rw [he]
  have hc : Continuous (fun z : ℝ × ℝ => |z.2| ^ n) := by fun_prop
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
  simpa only [one_mul] using (integrable_const (μ := W) (1 : ℝ)).mul_prod hγ

/-- The absolute factor itself belongs to every light pivot. -/
theorem memLp_cirLightFactorAbs {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) :
    MemLp (fun z : ℝ × ℝ => |z.2|) 2 (cirEnergyMeasure ν rate j false) := by
  simpa only [pow_one] using memLp_cirLightFactorPower hν hr j 1

end DufetelleMath.MathematicalFinance
