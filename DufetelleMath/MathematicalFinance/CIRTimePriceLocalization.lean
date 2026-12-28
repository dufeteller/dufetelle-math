/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceLocalization
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Lift geometric price-band localization to time-price product bounds. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

/-- A common bound on the time-integrated unit bands controls the time-price mass
at every smooth center by the same summable geometric coefficient. -/
theorem lintegral_cirPriceBandWeight_time_le_of_unit_bands {τ : Measure ℝ} [SFinite τ]
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (B : ℝ≥0∞)
    (hB : ∀ k : ℤ, (∫⁻ t, (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), f (t,x)) ∂τ) ≤ B) (j : ℤ) :
    (∫⁻ t, (∫⁻ x, ENNReal.ofReal (cirPriceBandWeight j x)*f (t,x)) ∂τ) ≤
      (ENNReal.ofReal (Real.exp 1)*∑' k : ℤ, ENNReal.ofReal (Real.exp (-|(k : ℝ)|)))*B := by
  let w (x : ℝ) := ENNReal.ofReal (cirPriceBandWeight j x)
  let F (x : ℝ) := ∫⁻ t, f (t,x) ∂τ
  have hw : Measurable w := by unfold w cirPriceBandWeight; fun_prop
  have hM : Measurable (fun z : ℝ × ℝ => w z.2*f z) := (hw.comp measurable_snd).mul hf
  have hBand (k : ℤ) : (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), F x) ≤ B := by
    change (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), ∫⁻ t, f (t,x) ∂τ) ≤ B
    have he := lintegral_lintegral_swap (μ := τ) (ν := volume.restrict (Ico (k : ℝ) ((k : ℝ)+1)))
      (f := fun t x => f (t,x)) hf.aemeasurable
    exact he.ge.trans (hB k)
  calc
    _ = ∫⁻ x, ∫⁻ t, w x*f (t,x) ∂τ :=
      lintegral_lintegral_swap (μ := τ) (ν := volume) (f := fun t x => w x*f (t,x)) hM.aemeasurable
    _ = ∫⁻ x, w x*F x := by
      apply lintegral_congr_ae
      refine ae_of_all _ fun x => ?_
      have hx : Measurable (fun t => f (t,x)) := by fun_prop
      exact lintegral_const_mul (w x) hx
    _ ≤ _ := lintegral_cirPriceBandWeight_le_of_unit_band_bound F B hBand j

/-- The same geometric localization bounds the square norm of a strongly measurable
state with a common time-price square budget on the unit bands. -/
theorem eLpNorm_cirPriceBandTime_le_of_unit_bands {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {τ : Measure ℝ} [SFinite τ]
    (u : ℝ × ℝ → E) (hu : StronglyMeasurable u) (B : ℝ≥0∞)
    (hB : ∀ k : ℤ, (∫⁻ t, (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), ‖u (t,x)‖ₑ ^ (2 : ℝ)) ∂τ) ≤ B)
    (j : ℤ) :
    let μ := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
    eLpNorm u 2 (τ.prod μ) ≤
      ((ENNReal.ofReal (Real.exp 1)*∑' k : ℤ, ENNReal.ofReal (Real.exp (-|(k : ℝ)|)))*B) ^ ((1 : ℝ)/2) := by
  intro μ
  letI : IsFiniteMeasure μ := cirPriceBandMeasure_finite (j : ℝ)
  let F (z : ℝ × ℝ) := ‖u z‖ₑ ^ (2 : ℝ)
  have hF : Measurable F := (ENNReal.continuous_rpow_const (y := 2)).measurable.comp hu.measurable.enorm
  have hw : Measurable (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ)) := by unfold cirPriceBandWeight; fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1/2)).mpr
  calc
    (∫⁻ z, F z ∂τ.prod μ) = ∫⁻ t, ∫⁻ x, F (t,x) ∂μ ∂τ := lintegral_prod F hF.aemeasurable
    _ = ∫⁻ t, (∫⁻ x, ENNReal.ofReal (cirPriceBandWeight j x)*F (t,x)) ∂τ := by
      apply lintegral_congr_ae
      refine ae_of_all _ fun t => ?_
      have ht : Measurable (fun x => F (t,x)) := by fun_prop
      exact lintegral_withDensity_eq_lintegral_mul volume hw ht
    _ ≤ _ := lintegral_cirPriceBandWeight_time_le_of_unit_bands F hF B hB j

end DufetelleMath.MathematicalFinance
