/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Foundations.MeasureTheory.L1Testing

/-! Strong L¹ stability of a quadratic testing form. -/

open MeasureTheory Filter Set
open scoped Topology

namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The dual quadratic form is continuous in its two coefficients for L¹.
The test and its divergence are bounded, as for smooth tests on a compact torus. -/
theorem quadratic_dual_tendsto (pn cn : ℕ → Ω → ℝ) (p c ψ divψ : Ω → ℝ)
    (hp : ∀ n, Integrable (pn n) μ) (hc : ∀ n, Integrable (cn n) μ)
    (hpl : Integrable p μ) (hcl : Integrable c μ)
    (hψ : AEStronglyMeasurable ψ μ) (hdiv : AEStronglyMeasurable divψ μ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbψ : ∀ᵐ x ∂μ, |ψ x| ≤ C) (hbdiv : ∀ᵐ x ∂μ, |divψ x| ≤ B)
    (hpn : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0))
    (hcn : Tendsto (fun n => ∫ x, |cn n x-c x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => -2*(∫ x, pn n x*divψ x ∂μ)-∫ x, cn n x*(ψ x)^2 ∂μ)
      atTop (𝓝 (-2*(∫ x, p x*divψ x ∂μ)-∫ x, c x*(ψ x)^2 ∂μ)) := by
  have hpconv := l1_test_integral_tendsto_of_ae_bound pn p divψ B hp hpl hdiv hB hbdiv hpn
  have hs : ∀ᵐ x ∂μ, |(ψ x)^2| ≤ C^2 := by
    filter_upwards [hbψ] with x hx
    rw [abs_of_nonneg (sq_nonneg _)]
    have hh := abs_le.mp hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hh.1)]
  have hcconv := l1_test_integral_tendsto_of_ae_bound cn c (fun x => (ψ x)^2) (C^2)
    hc hcl (hψ.pow 2) (sq_nonneg C) hs hcn
  exact (hpconv.const_mul (-2)).sub hcconv

end
end LSV
