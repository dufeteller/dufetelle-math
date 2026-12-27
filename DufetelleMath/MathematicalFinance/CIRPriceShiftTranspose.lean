/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftGraph
import DufetelleMath.MathematicalFinance.CIRPriceShiftWeight

/-! Change of variables in the stationary CIR weighted price integral. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

/-- A price shift preserves planar Lebesgue measure. -/
private theorem measurePreserving_cirPriceShiftVolume (h : ℝ) :
    MeasurePreserving (Homeomorph.addRight (h,0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)).toMeasurableEquiv volume volume := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (Homeomorph.addRight (h,0)).toMeasurableEquiv
  refine ⟨e.measurable,?_⟩
  rw [Measure.volume_eq_prod]
  have he : (e : ℝ × ℝ → ℝ × ℝ) = Prod.map (fun x : ℝ => x+h) id := by
    funext z
    exact Prod.ext rfl (add_zero _)
  rw [he,← Measure.map_prod_map volume volume (by fun_prop) measurable_id,
    (measurePreserving_add_right (volume : Measure ℝ) h).map_eq,Measure.map_id]

/-- A horizontal change of variables has the same density ratio at both
CIR weights, since the factor coordinate is fixed. -/
theorem cirEnergyDensity_priceShift (ν rate j h : ℝ) (heavy : Bool) (z : ℝ × ℝ) :
    cirEnergyDensity ν rate j heavy (z.1-h,z.2) =
      cirPriceShiftWeight j h z.1*cirEnergyDensity ν rate j heavy z := by
  unfold cirEnergyDensity cirPriceShiftWeight
  have hw : cirPriceBandWeight j z.1 ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- The weighted scalar pairing transposes a price shift to the opposite
shift of the second argument multiplied by the localization density ratio. -/
theorem cirEnergy_integral_priceShift {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)
    (f g : ℝ × ℝ → ℝ) :
    (∫ z, f (z.1+h,z.2)*g z ∂cirEnergyMeasure ν rate j heavy) =
      ∫ z, f z*(cirPriceShiftWeight j h z.1*g (z.1-h,z.2)) ∂cirEnergyMeasure ν rate j heavy := by
  let d := cirEnergyDensity ν rate j heavy
  have hd : Measurable (fun z => ENNReal.ofReal (d z)) :=
    (cirEnergyDensity_measurable ν rate j heavy).ennreal_ofReal
  have hD : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ENNReal.ofReal (d z) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hde (z : ℝ × ℝ) : (ENNReal.ofReal (d z)).toReal = d z := by
    rw [ENNReal.toReal_ofReal (cirEnergyDensity_nonneg hν hr j heavy z)]
  rw [cirEnergyMeasure_eq_withDensity,integral_withDensity_eq_integral_toReal_smul hd hD,
    integral_withDensity_eq_integral_toReal_smul hd hD]
  simp only [hde,smul_eq_mul]
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (Homeomorph.addRight (h,0)).toMeasurableEquiv
  let F (z : ℝ × ℝ) := d z*(f z*(cirPriceShiftWeight j h z.1*g (z.1-h,z.2)))
  change (∫ z, d z*(f (z.1+h,z.2)*g z)) = ∫ z, F z
  rw [← (measurePreserving_cirPriceShiftVolume h).integral_comp' F]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change d z*(f (z.1+h,z.2)*g z) = F (e z)
    have he : e z = (z.1+h,z.2) := Prod.ext rfl (add_zero _)
    have hr := cirEnergyDensity_priceShift ν rate j h heavy (z.1+h,z.2)
    change d (z.1+h-h,z.2) = cirPriceShiftWeight j h (z.1+h)*d (z.1+h,z.2) at hr
    rw [add_sub_cancel_right] at hr
    rw [he]
    dsimp only [F]
    rw [add_sub_cancel_right,hr]
    ring

/-- The weighted (L^2) pairing has the same price transposition formula. -/
theorem cirPriceShiftLp_weighted_pairing {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j h : ℝ) (heavy : Bool) (u v : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    (∫ z, cirPriceShiftLp hν hr j h heavy u z*v z ∂μ) =
      ∫ z, u z*(cirPriceShiftWeight j h z.1*v (z.1-h,z.2)) ∂μ := by
  intro μ
  rw [← cirEnergy_integral_priceShift hν hr j h heavy u v]
  apply integral_congr_ae
  filter_upwards [cirPriceShiftLp_ae hν hr j h heavy u] with z hz
  rw [hz]

end DufetelleMath.MathematicalFinance
