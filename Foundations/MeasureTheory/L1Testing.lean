/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Continuity of bounded tests under L¹ convergence
-/

open MeasureTheory Filter
open scoped Topology

namespace LSV

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Continuity of testing under genuine L¹ convergence. No common pointwise
dominating function or uniform bound on the approximating densities is assumed. -/
theorem l1_test_integral_tendsto_of_ae_bound (f : ℕ → Ω → ℝ) (g φ : Ω → ℝ) (C : ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hφ : AEStronglyMeasurable φ μ) (_hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, |φ x| ≤ C)
    (hconv : Tendsto (fun n => ∫ x, |f n x-g x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x*φ x ∂μ) atTop (𝓝 (∫ x, g x*φ x ∂μ)) := by
  have hi (u : Ω → ℝ) (hu : Integrable u μ) : Integrable (fun x => u x*φ x) μ := by
    apply (hu.abs.const_mul C).mono' (hu.aestronglyMeasurable.mul hφ)
    filter_upwards [hb] with x hx
    simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,mul_comm C] using mul_le_mul_of_nonneg_left hx (abs_nonneg (u x))
  have hnorm (n : ℕ) : ‖(∫ x, f n x*φ x ∂μ)-(∫ x, g x*φ x ∂μ)‖ ≤
      C*(∫ x, |f n x-g x| ∂μ) := by
    rw [← integral_sub (hi _ (hf n)) (hi _ hg),← integral_const_mul]
    apply le_trans (norm_integral_le_integral_norm _)
    apply integral_mono_ae
      ((hi _ (hf n)).sub (hi _ hg)).norm (((hf n).sub hg).abs.const_mul C)
    filter_upwards [hb] with x hx
    have he : f n x*φ x-g x*φ x = (f n x-g x)*φ x := by ring
    simp only [Pi.sub_apply] at *
    rw [he,Real.norm_eq_abs,abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (le_of_eq (mul_comm _ _))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg _) hnorm (by simpa using hconv.const_mul C))

end LSV
