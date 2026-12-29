/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLocalForm

/-! Real-valued recombination of the two channels including the derivative of the price variation. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

/-- Recombine the price and covariance variations before returning from
the conjugated currents. The price derivative affects only the drift. -/
theorem cirMovingCurrent_recombine {m : ℝ} (hm : 0 < m)
    (a D c r y x g u p q p' e : ℝ) :
    let F := a/2*x + c/r*g + (D*m+c*y)*u/Real.sqrt m
    let P := a/2*x + D*(Real.sqrt m*u)
    let I := p*P+p'*(a/2*(Real.sqrt m*u))+q*(F-P)
    e*(F+I) = a*(1+p)/2*(e*x) + c*(1+q)/r*(e*g) +
      ((D*(1+p)+a/2*p')*m+c*(1+q)*y)*(e*u)/Real.sqrt m := by
  intro F P I
  have he (d k z : ℝ) :
      (d*m+k*y)*z/Real.sqrt m = d*(Real.sqrt m*z)+k*y*z/Real.sqrt m := by
    have hh := (Real.sqrt_pos.mpr hm).ne'
    field_simp
    rw [Real.sq_sqrt hm.le]
    ring
  unfold I P F
  rw [he,he]
  ring

end DufetelleMath.MathematicalFinance
