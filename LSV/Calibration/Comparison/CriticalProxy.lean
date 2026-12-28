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


/-! # Critical integrability for a time-dependent price metric

The conditional tests satisfy scalar divergence equations. For a rough
weight the extra energy terms involve the square of a score times the
square of a price primitive. See docs/CRITICAL_PROXY.md.
-/

open MeasureTheory
set_option autoImplicit false
namespace LSV.Calibration.Comparison.CriticalProxy

/-- Differentiate a conditional moment n/q with n_t = B_x+C and
q_t = D_x. Here m=n/q, u=m_x, v=q_x, and e=(B-mD)/q. -/
theorem conditional_rule {q : ℝ} (hq : 0 < q)
    (m u v B D Bx Dx C : ℝ) :
    (Bx+C-m*Dx)/q =
      ((Bx-u*D-m*Dx)*q-(B-m*D)*v)/q^2 +
      (C+u*D)/q+(B-m*D)*v/q^2 := by
  field_simp
  ring

/-- Chain rule for w=1/s, s_t=B_x+C, with the divergence moved
outside the derivative of the reciprocal. -/
theorem reciprocal_rule {s : ℝ} (hs : 0 < s) (u B Bx C : ℝ) :
    -(Bx+C)/s^2 =
      (-Bx/s^2+2*B*u/s^3) - C/s^2 - 2*B*u/s^3 := by
  field_simp
  ring

/-- Normalized Young estimate at the parabolic exponent three. -/
theorem cubic_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (v : ℝ) :
    3*a*b^2*v^2 ≤ 2*b^3+a^3*v^6 := by
  linarith only [mul_nonneg (sq_nonneg (b-a*v^2))
    (show 0 ≤ 2*b+a*v^2 by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- At fixed time, the elementary one-dimensional supremum bound
yields the sixth moment estimate for the norm of the primitive. -/
theorem sixth_moment {v : Ω → ℝ} {M D : ℝ}
    (hi : Integrable (fun x => v x^2) μ)
    (hm : (∫ x, v x^2 ∂μ) ≤ M)
    (hs : ∀ᵐ x ∂μ, v x^4 ≤ 4*M*D) (hn : 0 ≤ M) (hd : 0 ≤ D) :
    (∫ x, v x^6 ∂μ) ≤ 4*M^2*D := by
  have h := integral_mono_of_nonneg (f := fun x => v x^6)
    (ae_of_all μ fun x => by positivity) (hi.const_mul (4*M*D)) (by
      filter_upwards [hs] with x hx
      exact (show v x^6 = v x^4*v x^2 by ring).le.trans
        (mul_le_mul_of_nonneg_right hx (sq_nonneg _)))
  rw [integral_const_mul] at h
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*M*D by positivity)]

/-- Use a free scale r. If the integral of the cubed score is at
most r^3, the loss is at most 2*r^2 times the slab energy. -/
theorem critical_loss {v b : Ω → ℝ} {E r : ℝ} (he : 0 < E) (hr : 0 < r)
    (hb : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hi : Integrable (fun x => b x^3) μ)
    (hj : Integrable (fun x => v x^6) μ)
    (hs : (∫ x, b x^3 ∂μ) ≤ r^3)
    (hv : (∫ x, v x^6 ∂μ) ≤ 4*E^3) :
    (∫ x, b x^2*v x^2 ∂μ) ≤ 2*r^2*E := by
  let a := r/E
  have ha : 0 < a := div_pos hr he
  have h := integral_mono_of_nonneg (f := fun x => 3*a*(b x^2*v x^2))
    (ae_of_all μ fun x => by positivity)
    ((hi.const_mul 2).add (hj.const_mul (a^3))) (by
      filter_upwards [hb] with x hx
      simp only [Pi.add_apply]
      linarith only [cubic_young ha.le hx (v x)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (hi.const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < 3*a by positivity)
  have heq : 2*r^3+a^3*(4*E^3) = 3*a*(2*r^2*E) := by
    unfold a
    field_simp
    ring
  linarith only [h, hs, mul_le_mul_of_nonneg_left hv (show 0 ≤ a^3 by positivity), heq]

end LSV.Calibration.Comparison.CriticalProxy
