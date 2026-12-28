/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeightedEnergyGraph

/-! Uniform control of price translations in both stationary CIR weights. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace DufetelleMath.MathematicalFinance

private theorem cirPriceBandMeasure_map_add_le (j h : ℝ) :
    Measure.map (fun x : ℝ => x+h) (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) ≤
      ENNReal.ofReal (Real.exp |h|) • volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j) := by
  refine Measure.le_iff.2 fun s hs => ?_
  let A (x : ℝ) := x+h
  let w (x : ℝ) := ENNReal.ofReal (cirPriceBandWeight j x)
  have hA : Measurable A := by fun_prop
  have e (t : Set ℝ) (ht : MeasurableSet t) :
      (∫⁻ x in t, w x) = ∫⁻ x, w x*t.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    rw [← lintegral_indicator ht]
    apply congrArg (fun f : ℝ → ℝ≥0∞ => ∫⁻ x, f x)
    funext x
    simpa only [mul_one] using indicator_mul_right t w (fun _ => (1 : ℝ≥0∞)) (i := x)
  change Measure.map A (volume.withDensity w) s ≤ (ENNReal.ofReal (Real.exp |h|) • volume.withDensity w) s
  rw [Measure.map_apply hA hs, Measure.smul_apply, smul_eq_mul, withDensity_apply _ (hs.preimage hA),
    withDensity_apply _ hs, e _ (hs.preimage hA), e _ hs]
  exact lintegral_cirPriceBandWeight_translate_le (s.indicator (fun _ => (1 : ℝ≥0∞))) j h

/-- Null sets of the weighted price measure pull back to null sets
under every horizontal translation. -/
theorem cirPriceBandMeasure_quasiMeasurePreserving_add (j h : ℝ) :
    Measure.QuasiMeasurePreserving (fun x : ℝ => x+h)
      (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))
      (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) :=
  ⟨by fun_prop, Measure.absolutelyContinuous_of_le_smul (cirPriceBandMeasure_map_add_le j h)⟩

/-- A price translation keeps the factor fixed and changes the weighted
CIR measure by at most the factor `exp |h|` in either pivot. -/
theorem cirEnergyMeasure_map_priceShift_le {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j h : ℝ) (heavy : Bool) :
    Measure.map (fun z : ℝ × ℝ => (z.1+h,z.2)) (cirEnergyMeasure ν rate j heavy) ≤
      ENNReal.ofReal (Real.exp |h|) • cirEnergyMeasure ν rate j heavy := by
  let A (x : ℝ) := x+h
  let μ := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let η := γ.withDensity (ENNReal.ofReal ∘ σ)
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  have : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have : IsLocallyFiniteMeasure η := IsLocallyFiniteMeasure.withDensity_ofReal (by cases heavy <;> simp [σ] <;> fun_prop)
  have hA : Measurable A := by fun_prop
  change Measure.map (Prod.map A (id : ℝ → ℝ)) (μ.prod η) ≤ _
  rw [← Measure.map_prod_map μ η hA measurable_id, Measure.map_id]
  change (Measure.map A μ).prod η ≤ ENNReal.ofReal (Real.exp |h|) • (μ.prod η)
  rw [← Measure.prod_smul_left]
  exact Measure.prod_mono (cirPriceBandMeasure_map_add_le j h) le_rfl

end DufetelleMath.MathematicalFinance
