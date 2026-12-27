/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Center

/-!
# The extra dissipative square in the price contribution of Section 5.1
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Center
variable {S : Slice} (F : Center S)

def priceWork (a J : ℝ) :=
  -(biased S fun y => (J+a*F.H y)*(F.H y-F.d))/2

theorem price_eq (a J : ℝ) :
    F.priceWork a J = -a/2*(F.X+F.Z) + J*F.d/2 := by
  have he (y : ℝ) : S.u y*y*S.mode.w y*((J+a*F.H y)*(F.H y-F.d)) =
      J*(S.u y*y*S.mode.w y*(F.H y-F.d)) + a*(S.u y*y*S.mode.w y*(F.H y*(F.H y-F.d))) := by
    ring
  unfold priceWork biased
  simp_rw [he]
  rw [integral_add (F.centered_d.1.const_mul _) (F.covariance.1.const_mul _),
    integral_const_mul,integral_const_mul,F.centered_d.2,F.covariance.2]
  have := S.M_pos
  field_simp
  ring

theorem linear_bound (J : ℝ) {δ : ℝ} (h : 0 < δ) :
    |J*F.d| ≤ δ*F.Z + J^2*(S.M/S.L)/(4*δ) := by
  have hl := S.L_pos
  have hm := S.M_pos
  rw [abs_mul,Z]
  field_simp
  have hs := sq_nonneg (2*δ*S.L*|F.d| - S.M*|J|)
  simp only [sub_sq,mul_pow,sq_abs] at hs
  linarith only [hs]

theorem price_bound {a : ℝ} (ha : 0 < a) (J : ℝ) :
    F.priceWork a J ≤ -a/2*F.X - a/4*F.Z + J^2*(S.M/S.L)/(4*a) := by
  have he := (le_abs_self _).trans (F.linear_bound J (half_pos ha))
  rw [F.price_eq]
  have he' : J^2*(S.M/S.L)/(4*(a/2)) = 2*(J^2*(S.M/S.L)/(4*a)) := by ring
  rw [he'] at he
  linarith only [he]

end Center

end
end LSV.Calibration.CIR
