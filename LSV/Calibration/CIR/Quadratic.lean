/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SectionCalculus
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Cauchy–Schwarz for densities dominated by a product
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ}

/-- The proof by discriminant also works when either total mass vanishes. -/
theorem integral_product_bound (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : AEStronglyMeasurable h μ)
    (hb : ∀ᵐ y ∂μ, 0 ≤ f y ∧ 0 ≤ g y ∧ h y ^ 2 ≤ f y * g y) :
    Integrable h μ ∧ (∫ y, h y ∂μ)^2 ≤ (∫ y, f y ∂μ) * (∫ y, g y ∂μ) := by
  have hi : Integrable h μ := by
    refine (hf.add hg).mono' hh ?_
    filter_upwards [hb] with y hy
    rw [Real.norm_eq_abs]
    change |h y| ≤ f y + g y
    nlinarith [hy.1,hy.2.1,hy.2.2,sq_abs (h y),sq_nonneg (f y-g y)]
  refine ⟨hi,?_⟩
  have hd : ∀ t : ℝ, 0 ≤ (∫ y, f y ∂μ) * (t*t) + 2*(∫ y, h y ∂μ)*t + (∫ y, g y ∂μ) := by
    intro t
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (hf.mul_const _) ((hi.const_mul _).mul_const _),
      ← integral_add (f := fun x => f x * (t*t) + 2*h x*t)
        ((hf.mul_const _).add ((hi.const_mul _).mul_const _)) hg]
    apply integral_nonneg_of_ae
    filter_upwards [hb] with y hy
    have hu : 0 ≤ f y * (t*t) := mul_nonneg hy.1 (mul_self_nonneg _)
    have ht := mul_le_mul_of_nonneg_right hy.2.2 (sq_nonneg t)
    have hs : |2*h y*t| ≤ f y * (t*t) + g y := by
      apply le_of_sq_le_sq _ (add_nonneg hu hy.2.1)
      rw [sq_abs]
      nlinarith only [ht,sq_nonneg (f y*(t*t)-g y)]
    change 0 ≤ f y * (t*t) + 2*h y*t + g y
    linarith [(abs_le.mp hs).1]
  have he := discrim_le_zero hd
  unfold discrim at he
  linarith


end
end LSV.Calibration.CIR
