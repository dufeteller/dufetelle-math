/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerSquareSectionNorm
import DufetelleMath.MathematicalFinance.CIRTimePriceLocalization

/-! Weighted time-price square control from physical Bochner representatives on the unit bands. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The uniform norm of compatible local square-time, square-price Bochner representatives
controls the physical time-price norm at every smooth center. -/
theorem eLpNorm_cirPriceBandTime_le_of_bochner_unit_bands {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {τ : Measure ℝ} [SFinite τ]
    (u : ℝ × ℝ → E) (hu : StronglyMeasurable u) {B : ℝ}
    (v : ∀ k : ℤ, Lp (Lp E 2 (volume.comap (Subtype.val : Icc (k : ℝ) ((k : ℝ)+1) → ℝ))) 2 τ)
    (hvB : ∀ k : ℤ, ‖v k‖ ≤ B)
    (hv : ∀ k : ℤ, ∀ᵐ t ∂τ, (fun x : Icc (k : ℝ) ((k : ℝ)+1) => u (t,x))
      =ᵐ[volume.comap (Subtype.val : Icc (k : ℝ) ((k : ℝ)+1) → ℝ)] v k t) (j : ℤ) :
    let μ := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
    eLpNorm u 2 (τ.prod μ) ≤
      ((ENNReal.ofReal (Real.exp 1)*∑' k : ℤ, ENNReal.ofReal (Real.exp (-|(k : ℝ)|)))*
        ENNReal.ofReal B ^ (2 : ℝ)) ^ ((1 : ℝ)/2) := by
  intro μ
  apply eLpNorm_cirPriceBandTime_le_of_unit_bands u hu (ENNReal.ofReal B ^ (2 : ℝ)) _ j
  intro k
  let I := Icc (k : ℝ) ((k : ℝ)+1)
  let ν := volume.comap (Subtype.val : I → ℝ)
  let F (t x : ℝ) := ‖u (t,x)‖ₑ ^ (2 : ℝ)
  have he (t : ℝ) : ∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), F t x = ∫⁻ x : I, F t x ∂ν := by
    rw [restrict_Ico_eq_restrict_Icc]
    exact (lintegral_subtype_comap measurableSet_Icc (F t)).symm
  calc
    _ = ∫⁻ t, (∫⁻ x : I, F t x ∂ν) ∂τ :=
      lintegral_congr_ae (ae_of_all _ he)
    _ = ‖v k‖ₑ ^ (2 : ℝ) :=
      lintegral_lintegral_enorm_pow_two_eq_lp_sections (v k) (fun t (x : I) => u (t,x)) (hv k)
    _ ≤ _ := by
      apply ENNReal.rpow_le_rpow (z := 2) _ (by norm_num)
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hvB k)

/-- The compatible Bochner bands define a square-integrable physical time-price field
under every localized smooth weight. -/
theorem memLp_cirPriceBandTime_of_bochner_unit_bands {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {τ : Measure ℝ} [SFinite τ]
    (u : ℝ × ℝ → E) (hu : StronglyMeasurable u) {B : ℝ}
    (v : ∀ k : ℤ, Lp (Lp E 2 (volume.comap (Subtype.val : Icc (k : ℝ) ((k : ℝ)+1) → ℝ))) 2 τ)
    (hvB : ∀ k : ℤ, ‖v k‖ ≤ B)
    (hv : ∀ k : ℤ, ∀ᵐ t ∂τ, (fun x : Icc (k : ℝ) ((k : ℝ)+1) => u (t,x))
      =ᵐ[volume.comap (Subtype.val : Icc (k : ℝ) ((k : ℝ)+1) → ℝ)] v k t) (j : ℤ) :
    MemLp u 2 (τ.prod (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ)))) := by
  rw [memLp_iff]
  apply lt_of_le_of_lt (eLpNorm_cirPriceBandTime_le_of_bochner_unit_bands u hu v hvB hv j)
  rw [lt_top_iff_ne_top]
  apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top summable_cirPriceBandEnvelope.tsum_ofReal_lt_top.ne)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)

end DufetelleMath.MathematicalFinance
