/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

import Mathlib.Analysis.InnerProductSpace.Basic

/-! # A smooth proxy for the reference density

The price flux has mass zero even after convolution. Recenter the test
rather than the exact density. See docs/APPROXIMATE_REFERENCE.md.
-/

open MeasureTheory
open scoped RealInnerProductSpace
set_option autoImplicit false
namespace LSV.Calibration.Comparison.ApproximateReference

/-- All profiles are divided by the proxy density. H is the ratio of
the actual reference to the proxy. The smooth correction is independent
of H and the remaining defect contains H-1. -/
theorem split {z : ℝ} (hz : 0 < z) (q f A c H : ℝ) :
    let m := q*(z^2-1)
    A*(q*H+f)-z^2*A*q*H = A*(f-m)-A*m*(H-1) ∧
    c*(q*H+f)-z*c*q*H =
      c*(f-m)+c*m*(z/(1+z))-c*m*(H-1)/(1+z) := by
  dsimp
  constructor
  · ring
  · field_simp
    ring

/-- Recenter by any scalar, with no derivative of that scalar. -/
theorem recenter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f j : Ω → ℝ} (hi : Integrable j μ) (hp : Integrable (fun y => f y*j y) μ)
    (hz : ∫ y, j y ∂μ = 0) (m : ℝ) :
    (∫ y, (f y-m)*j y ∂μ) = ∫ y, f y*j y ∂μ := by
  simp_rw [sub_mul]
  rw [integral_sub hp (hi.const_mul _),integral_const_mul,hz,mul_zero,sub_zero]

/-- Oscillation controls the scalar times the error, including a
mollification defect b. -/
theorem oscillation_cost {m c x b d δ : ℝ}
    (hx : 0 ≤ x) (hd : 0 ≤ d) (hm : |m| ≤ c*x+b)
    (hc : c*d ≤ δ) : |m| * d ≤ δ*x+b*d := by
  linarith [mul_le_mul_of_nonneg_right hm hd, mul_le_mul_of_nonneg_right hc hx]

/-- The perturbed principal part has a positive reserve if the
weighted approximation error δ is below the correlation margin. -/
theorem perturbation_reserve {κ δ : ℝ} (hk : 0 ≤ κ) (hd : 0 ≤ δ)
    (hs : κ+(1+κ)*δ < 1)
    {x y P Z : ℝ} (hy : 0 ≤ y)
    (hp : (1-δ)*x^2 ≤ P) (hz : Z ≤ κ*(1+δ)*x) :
    0 < 1-κ-(1+κ)*δ ∧
    (1-κ-(1+κ)*δ)*(x^2+y^2) ≤ P+y^2-2*Z*y := by
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_right hz hy, mul_nonneg hd (sq_nonneg y),
      mul_nonneg (show 0 ≤ κ*(1+δ) by positivity) (sq_nonneg (x-y))]

/-- Hilbert space price pairing with a perturbation measured relative
to the square root of the diagonal energy. -/
theorem pairing_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g e : E) {δ : ℝ} (he : ‖e‖ ≤ δ*‖g‖) :
    (1-δ)*‖g‖^2 ≤ ⟪g,g-e⟫ := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  linarith [(le_abs_self _).trans (abs_real_inner_le_norm g e),
    mul_le_mul_of_nonneg_left he (norm_nonneg g)]

end LSV.Calibration.Comparison.ApproximateReference
