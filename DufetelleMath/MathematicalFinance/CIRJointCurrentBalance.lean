/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalDivergenceValues

/-! Scalar balances for the two normalized horizontal derivative currents. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open private priceCurrentValue from DufetelleMath.MathematicalFinance.CIRLocalDivergenceValues

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

include hν hr in
/-- The extra price current gives a variance increment and its corresponding drift. -/
theorem cirJointCurrent_price_balance (a b e w w' q L F F' y S U X XX : ℝ)
    (hy : 0 < y) (hF : F' = -(L-q)*F) :
    let A := cirNormalizedPriceFactor ν rate a
    let P := a/2*w*F
    let dP := a/2*w'*F + a/2*w*F'
    let m := rate*y/ν
    let s := Real.sqrt m
    cirFibreCurrentValue ν rate A (A*(1+q)) (b*w) (b*w'+e*w) y S U * (s*(F*X)) +
        S*(F*(m*(a/2)*b*w*(XX-X))) =
      S*(m*((e*(P*X) + b*(dP*X + P*XX)) + L*(b*(P*X)))) + U*(s*(b*(P*X))) := by
  intro A P dP m s
  have hs : s^2 = m := Real.sq_sqrt (div_pos (mul_pos hr hy) (zero_lt_one.trans hν)).le
  rw [← priceCurrentValue hν hr a q (b*w) (b*w'+e*w) y S U]
  change (a*(b*w)/2*U + (a/2*(1+q)*(b*w) + a/2*(b*w'+e*w))*s*S) * (s*(F*X)) + _ = _
  dsimp only [dP,P]
  rw [hF,← hs]
  ring

private theorem mixed_aux (r r' s m c c' b e w w' q L F F' y t S U Y XY : ℝ)
    (hF : F' = -(L-q)*F) (hm : m*r = y) (hs : s*r = t*r') (ht : t^2 = y) :
    let P := r*(c*w*F)
    let dP := r*((c'*w + c*w')*F + c*w*F')
    (c*((b*w)*(r'*U)+(b*w'+e*w)*(t*S))+(c'+c*q)*(b*w*(t*S))) * (t*(F*Y)) +
        S*(F*(c*y*b*w*XY)) =
      S*(m*((e*(P*Y) + b*(dP*Y + P*XY)) + L*(b*(P*Y)))) + U*(s*(b*(P*Y))) := by
  intro P dP
  dsimp only [P,dP]
  rw [hF]
  linear_combination
    -(S * (e * (c*w*F*Y) + b * ((c'*w + c*w'+c*w*q)*F*Y + c*w*F*XY))) * hm
    - (U*b*c*w*F*Y) * hs
    + (S * (c*(b*w'+e*w)+(c'+c*q)*b*w) * F*Y) * ht

include hν hr in
/-- Differentiating the mixed current in price avoids a vertical derivative of
the correlation perturbation. The formula also covers c equal to zero. -/
theorem cirJointCurrent_mixed_balance (c c' b e w w' q L F F' y S U Y XY : ℝ)
    (hy : 0 < y) (hF : F' = -(L-q)*F) :
    let P := ν/rate*(c*w*F)
    let dP := ν/rate*((c'*w+c*w')*F + c*w*F')
    let m := rate*y/ν
    let s := Real.sqrt m
    cirFibreCurrentValue ν rate c (c'+c*q) (b*w) (b*w'+e*w) y S U * (Real.sqrt y*(F*Y)) +
        S*(F*(c*y*b*w*XY)) =
      S*(m*((e*(P*Y) + b*(dP*Y + P*XY)) + L*(b*(P*Y)))) + U*(s*(b*(P*Y))) := by
  have hn := zero_lt_one.trans hν
  have hm : rate*y/ν*(ν/rate) = y := by field_simp
  have hs : Real.sqrt (rate*y/ν)*(ν/rate) = Real.sqrt y*Real.sqrt (ν/rate) := by
    have h := congrArg Real.sqrt hm
    rw [Real.sqrt_mul (div_pos (mul_pos hr hy) hn).le] at h
    rw [← h,mul_assoc,Real.mul_self_sqrt (div_pos hn hr).le]
  exact mixed_aux (ν/rate) (Real.sqrt (ν/rate)) (Real.sqrt (rate*y/ν)) (rate*y/ν)
    c c' b e w w' q L F F' y (Real.sqrt y) S U Y XY hF hm hs (Real.sq_sqrt hy.le)

end DufetelleMath.MathematicalFinance
