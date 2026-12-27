/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerSquareSectionNorm
import DufetelleMath.MathematicalFinance.CIRTimePriceLocalization

/-! Lift uniform mixed price jets to the joint time, price, and factor square norm. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- A physical field with a common bound for its three nested Bochner norms on the unit
bands has a global joint square norm at every smooth price center. -/
theorem eLpNorm_cirTimePriceFactor_le_of_bochner_unit_bands {Y : Type*} [MeasurableSpace Y]
    {τ : Measure ℝ} [SFinite τ] {γ : Measure Y} [SFinite γ]
    (u : (ℝ × ℝ) × Y → ℝ) (hu : Measurable u) {B : ℝ}
    (v : ∀ k : ℤ, Lp (Lp (Lp ℝ 2 γ) 2 (volume.comap (Subtype.val : Icc (k : ℝ) ((k : ℝ)+1) → ℝ))) 2 τ)
    (hvB : ∀ k : ℤ, ‖v k‖ ≤ B)
    (hv : ∀ k : ℤ, ∀ᵐ t ∂τ, ∀ᵐ (x : Icc (k : ℝ) ((k : ℝ)+1))
      ∂(volume.comap (Subtype.val : Icc (k : ℝ) ((k : ℝ)+1) → ℝ)),
      (fun y => u ((t,x),y)) =ᵐ[γ] (fun y => v k t x y)) (j : ℤ) :
    let μ := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
    eLpNorm u 2 ((τ.prod μ).prod γ) ≤
      ((ENNReal.ofReal (Real.exp 1)*∑' k : ℤ, ENNReal.ofReal (Real.exp (-|(k : ℝ)|)))*
        ENNReal.ofReal B ^ (2 : ℝ)) ^ ((1 : ℝ)/2) := by
  intro μ
  let _ : IsFiniteMeasure μ := cirPriceBandMeasure_finite (j : ℝ)
  let U (z : (ℝ × ℝ) × Y) := ‖u z‖ₑ ^ (2 : ℝ)
  let F (z : ℝ × ℝ) := ∫⁻ y, U (z,y) ∂γ
  have hU : Measurable U := (ENNReal.continuous_rpow_const (y := 2)).measurable.comp hu.enorm
  have hF : Measurable F := hU.lintegral_prod_right'
  have hw : Measurable (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ)) := by unfold cirPriceBandWeight; fun_prop
  have hBand (k : ℤ) : (∫⁻ t, (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), F (t,x)) ∂τ) ≤ ENNReal.ofReal B ^ (2 : ℝ) := by
    let I := Icc (k : ℝ) ((k : ℝ)+1)
    let ν := volume.comap (Subtype.val : I → ℝ)
    have he (t : ℝ) : ∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), F (t,x) = ∫⁻ x : I, F (t,x) ∂ν := by
      rw [restrict_Ico_eq_restrict_Icc]
      exact (lintegral_subtype_comap measurableSet_Icc (fun x => F (t,x))).symm
    have h₀ : (∫⁻ t, ∫⁻ x : I, F (t,x) ∂ν ∂τ) =
        ∫⁻ t, ∫⁻ x : I, ‖v k t x‖ₑ ^ (2 : ℝ) ∂ν ∂τ := by
      apply lintegral_congr_ae
      filter_upwards [hv k] with t ht
      apply lintegral_congr_ae
      filter_upwards [ht] with x hx
      have hx' : (fun y => u ((t,x),y)) =ᵐ[γ] (fun y => v k t x y) := hx
      exact (lintegral_congr_ae (hx'.mono fun y hy => congrArg (fun r : ℝ => ‖r‖ₑ ^ (2 : ℝ)) hy)).trans
        (lintegral_enorm_pow_two_eq_lp (v k t x))
    calc
      _ = ∫⁻ t, ∫⁻ x : I, F (t,x) ∂ν ∂τ := lintegral_congr_ae (ae_of_all _ he)
      _ = ∫⁻ t, ∫⁻ x : I, ‖v k t x‖ₑ ^ (2 : ℝ) ∂ν ∂τ := h₀
      _ = ‖v k‖ₑ ^ (2 : ℝ) :=
        lintegral_lintegral_enorm_pow_two_eq_lp_sections (v k) (fun t (x : I) => v k t x)
          (ae_of_all _ fun _ => EventuallyEq.rfl)
      _ ≤ _ := by
        apply ENNReal.rpow_le_rpow (z := 2) _ (by norm_num)
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hvB k)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow (z := 1/2) _ (by norm_num)
  calc
    (∫⁻ z, U z ∂(τ.prod μ).prod γ) = ∫⁻ z, F z ∂τ.prod μ := lintegral_prod U hU.aemeasurable
    _ = ∫⁻ t, ∫⁻ x, F (t,x) ∂μ ∂τ := lintegral_prod F hF.aemeasurable
    _ = ∫⁻ t, (∫⁻ x, ENNReal.ofReal (cirPriceBandWeight (j : ℝ) x)*F (t,x)) ∂τ := by
      apply lintegral_congr_ae
      refine ae_of_all _ fun t => ?_
      exact lintegral_withDensity_eq_lintegral_mul volume hw (hF.comp measurable_prodMk_left)
    _ ≤ _ := lintegral_cirPriceBandWeight_time_le_of_unit_bands F hF _ hBand j

end DufetelleMath.MathematicalFinance
