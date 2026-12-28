/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalRelativeEntropyTime

open MeasureTheory Set

namespace DufetelleMath.MathematicalFinance

/-- The time derivative of the weighted quadratic energy on a compact domain.
For the tangent, the weight is the inverse reference conditional density. The
coefficient of the time derivative of the weight is exactly the square of the
perturbation. -/
theorem hasDerivAt_weighted_tangent_energy {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (ν : Measure Z)
    {R : Set Z} (hc : IsCompact R) (hm : MeasurableSet R) [IsFiniteMeasure (ν.restrict R)]
    (u g du dg : ℝ × Z → ℝ) {l r t : ℝ} (hl : l < t) (hr : t < r)
    (cu : ContinuousOn u (Icc l r ×ˢ R)) (cg : ContinuousOn g (Icc l r ×ˢ R))
    (cdu : ContinuousOn du (Icc l r ×ˢ R)) (cdg : ContinuousOn dg (Icc l r ×ˢ R))
    (hu : ∀ s ∈ Icc l r, ∀ z ∈ R, HasDerivAt (fun v => u (v,z)) (du (s,z)) s)
    (hg : ∀ s ∈ Icc l r, ∀ z ∈ R, HasDerivAt (fun v => g (v,z)) (dg (s,z)) s) :
    HasDerivAt (fun s => ∫ z in R, g (s,z) * (u (s,z))^2 ∂ν)
      (∫ z in R, 2 * (g (t,z) * u (t,z) * du (t,z)) + dg (t,z) * (u (t,z))^2 ∂ν) t := by
  apply LSV.hasDerivAt_integral_compact_local ν hc hm _ _ hl hr (cg.mul (cu.pow 2))
    ((continuousOn_const.mul ((cg.mul cu).mul cdu)).add (cdg.mul (cu.pow 2)))
  intro s hs z hz
  convert (hg s hs z hz).mul ((hu s hs z hz).pow 2) using 1
  norm_num [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  ring

/-- The derivative of the inverse reference weight contributes a lower-order
term with its uniform bound on the same spatial domain. -/
theorem weighted_tangent_energy_time_error {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (u g du dg : Z → ℝ) (B : ℝ)
    (hu : Integrable (fun z => (u z)^2) ν)
    (hprincipal : Integrable (fun z => g z * u z * du z) ν)
    (hweight : Integrable (fun z => dg z * (u z)^2) ν)
    (hB : ∀ᵐ z ∂ν, |dg z| ≤ B) :
    |(∫ z, 2 * (g z * u z * du z) + dg z * (u z)^2 ∂ν) -
      2 * ∫ z, g z * u z * du z ∂ν| ≤ B * ∫ z, (u z)^2 ∂ν := by
  rw [integral_add (hprincipal.const_mul 2) hweight, integral_const_mul, add_sub_cancel_left]
  refine (MeasureTheory.abs_integral_le_integral_abs (μ := ν)).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae hweight.abs (hu.const_mul B) ?_
  filter_upwards [hB] with z hz
  rw [abs_mul, abs_of_nonneg (sq_nonneg (u z))]
  exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)

end DufetelleMath.MathematicalFinance
