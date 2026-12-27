/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Lower-order errors after testing a divergence current with a weighted field. -/

open MeasureTheory
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

private theorem abs_integral_mul_mul_le {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (b v w : Z → ℝ) (B : ℝ) (hB₀ : 0 ≤ B) (hB : ∀ᵐ z ∂ν, |b z| ≤ B)
    (hv : MemLp v 2 ν) (hw : MemLp w 2 ν) :
    |∫ z, b z * v z * w z ∂ν| ≤ B * (lpNorm v 2 ν * lpNorm w 2 ν) := by
  have ivw : Integrable (fun z => ‖v z‖ * ‖w z‖) ν := hv.norm.integrable_mul hw.norm
  have hv' : MemLp v (ENNReal.ofReal 2) ν := by simpa using hv
  have hw' : MemLp w (ENNReal.ofReal 2) ν := by simpa using hw
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hv' hw'
  have he (f : Z → ℝ) (hf : AEStronglyMeasurable f ν) :
      lpNorm f 2 ν = (∫ z, ‖f z‖ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
    norm_num
  rw [← he v hv.aestronglyMeasurable, ← he w hw.aestronglyMeasurable] at h
  have point : ∀ᵐ z ∂ν, |b z * v z * w z| ≤ B * (‖v z‖ * ‖w z‖) := by
    filter_upwards [hB] with z hz
    rw [abs_mul, abs_mul, mul_assoc, ← Real.norm_eq_abs (v z), ← Real.norm_eq_abs (w z)]
    exact mul_le_mul_of_nonneg_right hz (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    _ ≤ ∫ z, |b z * v z * w z| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ z, B * (‖v z‖ * ‖w z‖) ∂ν :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (ivw.const_mul B) point
    _ = B * ∫ z, ‖v z‖ * ‖w z‖ ∂ν := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h hB₀

/-- In a spatial current, subtracting the principal weighted-gradient pairing
leaves two terms. The derivative of the weight multiplies the undifferentiated
perturbation, and the lower-order current multiplies its first derivative. -/
theorem tangent_test_current_error_le {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (u du g dg X P R : Z → ℝ) (B : ℝ) (hB₀ : 0 ≤ B) (hX : ∀ z, X z = P z + R z)
    (hg : ∀ᵐ z ∂ν, |g z| ≤ B) (hdg : ∀ᵐ z ∂ν, |dg z| ≤ B)
    (hu : MemLp u 2 ν) (hdu : MemLp du 2 ν) (hX₂ : MemLp X 2 ν) (hR₂ : MemLp R 2 ν)
    (i₁ : Integrable (fun z => dg z * u z * X z) ν)
    (i₂ : Integrable (fun z => g z * du z * R z) ν) :
    |∫ z, (dg z * u z + g z * du z) * X z - (g z * du z) * P z ∂ν| ≤
      B * (lpNorm u 2 ν * lpNorm X 2 ν + lpNorm du 2 ν * lpNorm R 2 ν) := by
  have he (z : Z) : (dg z * u z + g z * du z) * X z - (g z * du z) * P z =
      dg z * u z * X z + g z * du z * R z := by
    rw [hX z]
    ring
  simp_rw [he]
  rw [integral_add i₁ i₂, mul_add]
  exact (abs_add_le ..).trans (add_le_add
    (abs_integral_mul_mul_le dg u X B hB₀ hdg hu hX₂)
    (abs_integral_mul_mul_le g du R B hB₀ hg hdu hR₂))

end DufetelleMath.MathematicalFinance
