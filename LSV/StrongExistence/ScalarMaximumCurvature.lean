/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.SmoothAbsoluteComparison

/-! The second-order error in smoothing the maximum of two scalar
solutions with the same Brownian input. -/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV

/-- On a common localization, the squared difference of the diffusions
is the bracket density of the scalar difference. The Lipschitz bound
makes the curvature term vanish in expectation, without a local time
theorem or a spatial derivative of the drift. -/
theorem scalar_maximum_curvature_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Y σX σY : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hσX : Measurable σX) (hσY : Measurable σY)
    {R L : ℝ} (hR : 0 ≤ R)
    (hState : ∀ᵐ ω ∂μ, |X ω - Y ω| ≤ R)
    (hDiff : ∀ᵐ ω ∂μ, |σX ω - σY ω| ≤ L * |X ω - Y ω|)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω,
      deriv (deriv (smoothAbsolute (ε n))) (X ω - Y ω) * (σX ω - σY ω)^2 ∂μ)
      atTop (𝓝 0) := by
  apply smoothAbsolute_integral_curvature_tendsto μ (fun ω => X ω - Y ω)
    (fun ω => (σX ω - σY ω)^2) (fun _ => L^2 * R)
    (hX.sub hY) ((hσX.sub hσY).pow_const 2) (integrable_const _) _ ε hε hlim
  filter_upwards [hState,hDiff] with ω hx hs
  have he := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs, mul_pow] at he
  refine ⟨sq_nonneg _,he.trans ?_,mul_nonneg (sq_nonneg _) hR⟩
  have he' : L ^ 2 * (|X ω - Y ω| * |X ω - Y ω|) ≤
      L ^ 2 * (R * |X ω - Y ω|) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (sq_nonneg L)
  simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using he'

end LSV
