/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! Scalar identities for the physical generator before integration. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

/-- The derivative of the normalized reference coefficient takes the
price score from the localization weight to the physical one. -/
theorem cirGeneratorPriceProfile_balance (a f : ℝ → ℝ)
    {x L q : ℝ} (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x)
    (hs : deriv f x = -(L-q)*f x) :
    deriv (fun r => a r/2*f r) x =
      (deriv a x/2 + a x/2*(1+q))*f x - (L+1)*(a x/2*f x) := by
  refine ((ha.hasDerivAt.div_const 2).mul hf.hasDerivAt).deriv.trans ?_
  rw [hs]
  ring

/-- The normalized flux plus the generator equals the two adjoint
sums. Here s is the square root of the normalized factor, t the
square root of the factor and r the ratio of the two roots. -/
theorem cirGeneratorFlux_algebra (a b c f L dp m d y e S U V X Y XX XY YY s t r : ℝ)
    (hs : s ≠ 0) (hr : r ≠ 0) (hst : s = r*t)
    (hp : dp = b*f - (L+1)*(a/2*f)) :
    (a/2*U + c/r*V + (b*m+c*d)*S/s) * (s*(f*X)) + e*V*(t*(f*Y)) +
      S*(f*(m*(a/2)*(XX-X) + c*y*XY + e*(d*Y + y*YY))) =
    (S*(m*((dp*X + a/2*f*XX) + L*(a/2*f*X))) + U*(s*(a/2*f*X))) +
    (S*(d*(c*f*X + e*f*Y) + y*(c*f*XY + e*f*YY)) + V*(t*(c*f*X + e*f*Y))) := by
  have he : (a/2*U + c/r*V + (b*m+c*d)*S/s)*s =
      a/2*U*s + c*V*t + (b*m+c*d)*S := by
    rw [add_mul,div_mul_cancel₀ _ hs,add_mul]
    have hc : c/r*V*s = c*V*t := by
      rw [hst,← mul_assoc,mul_right_comm (c/r) V r,div_mul_cancel₀ _ hr]
    rw [hc]
  rw [← mul_assoc _ s (f*X),he,hp]
  ring

end DufetelleMath.MathematicalFinance
