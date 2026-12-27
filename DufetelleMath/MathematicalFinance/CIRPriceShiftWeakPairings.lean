/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftGraph

/-! Exact change of variables for physical CIR weak tests under a price shift. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace DufetelleMath.MathematicalFinance

/-- Dividing an interior integrand by the energy density realizes the
original planar Lebesgue pairing. -/
theorem cirEnergy_integral_div_density {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) (f : ℝ × ℝ → ℝ) (hf : ∀ z, z.2 ≤ 0 → f z = 0) :
    (∫ z, f z/cirEnergyDensity ν rate j heavy z ∂cirEnergyMeasure ν rate j heavy) = ∫ z, f z := by
  rw [cirEnergyMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    ((cirEnergyDensity_measurable ν rate j heavy).ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change (ENNReal.ofReal (cirEnergyDensity ν rate j heavy z)).toReal •
      (f z/cirEnergyDensity ν rate j heavy z) = f z
    rw [ENNReal.toReal_ofReal (cirEnergyDensity_nonneg hν hr j heavy z), smul_eq_mul]
    by_cases hz : 0 < z.2
    · exact mul_div_cancel₀ _ ((cirEnergyDensity_interior hν hr j heavy).2 z hz).ne'
    · rw [hf z (le_of_not_gt hz),zero_div,mul_zero]

/-- Horizontal translation of a weighted scalar field moves to the opposite
translation of its unweighted compact test. -/
theorem cirPriceShiftLp_weak_pairing {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j h : ℝ) (heavy : Bool) (u : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy))
    (φ : ℝ × ℝ → ℝ) (hφ : ∀ z, z.2 ≤ 0 → φ z = 0) :
    let μ := cirEnergyMeasure ν rate j heavy
    let d := cirEnergyDensity ν rate j heavy
    (∫ z, cirPriceShiftLp hν hr j h heavy u z * (φ z/d z) ∂μ) =
      ∫ z, u z * (φ (z.1-h,z.2)/d z) ∂μ := by
  intro μ d
  let f (z : ℝ × ℝ) := u (z.1+h,z.2)*φ z
  let g (z : ℝ × ℝ) := u z*φ (z.1-h,z.2)
  have hf : ∀ z : ℝ × ℝ, z.2 ≤ 0 → f z = 0 := fun z hz => by simp [f,hφ z hz]
  have hg : ∀ z : ℝ × ℝ, z.2 ≤ 0 → g z = 0 := fun z hz => by simp [g,hφ (z.1-h,z.2) hz]
  calc
    _ = ∫ z, f z/d z ∂μ := by
      apply integral_congr_ae
      filter_upwards [cirPriceShiftLp_ae hν hr j h heavy u] with z hz
      rw [hz, mul_div_assoc]
    _ = ∫ z, f z := cirEnergy_integral_div_density hν hr j heavy f hf
    _ = ∫ z, g z := by
      have he : (fun z : ℝ × ℝ => g (z+(h,0))) = f := by
        funext z
        change u (z+(h,0))*φ (z.1+h-h,z.2+0) = _
        rw [add_sub_cancel_right,add_zero]
        have hz : z+(h,0) = (z.1+h,z.2) := Prod.ext rfl (add_zero _)
        rw [hz]
      let E : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (Homeomorph.addRight (h,0)).toMeasurableEquiv
      have hE : MeasurePreserving E volume volume := by
        refine ⟨E.measurable, ?_⟩
        rw [Measure.volume_eq_prod]
        have hMap : (E : ℝ × ℝ → ℝ × ℝ) = Prod.map (fun x : ℝ => x+h) id := by
          funext z
          exact Prod.ext rfl (add_zero _)
        rw [hMap, ← Measure.map_prod_map volume volume (by fun_prop) measurable_id,
          (measurePreserving_add_right (volume : Measure ℝ) h).map_eq, Measure.map_id]
      rw [← he]
      exact hE.integral_comp' g
    _ = ∫ z, g z/d z ∂μ := (cirEnergy_integral_div_density hν hr j heavy g hg).symm
    _ = _ := by simp only [g, mul_div_assoc]

end DufetelleMath.MathematicalFinance
