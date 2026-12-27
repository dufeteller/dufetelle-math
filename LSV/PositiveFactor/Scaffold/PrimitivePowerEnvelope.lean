/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitivePeriodicBounds

/-! From the asymmetric log envelopes to the actual primitive moment tests.
Positive and negative powers are kept separate to preserve gamma+omega. -/
open MeasureTheory Set
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section

/-- The factor 2 is not needed: on each half line only one rate is active. -/
theorem positive_asymmetric_power_envelope (ell z q C u v : ℝ)
    (hq : 0 ≤ q) (h : ell ≤ C+u*max z 0+v*max (-z) 0) :
    (Real.exp ell)^q ≤ Real.exp (q*C)*(Real.exp (q*u*z)+Real.exp (-(q*v)*z)) := by
  rw [positive_exp_rpow]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hq)
  calc
    _ ≤ Real.exp (q*(C+u*max z 0+v*max (-z) 0)) := he
    _ ≤ _ := by
      by_cases hz : 0 ≤ z
      · rw [max_eq_left hz,max_eq_right (by linarith : -z≤0),mul_zero,add_zero,
          show q*(C+u*z)=q*C+q*u*z by ring,Real.exp_add]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le
      · have hz' : z≤0 := le_of_not_ge hz
        rw [max_eq_right hz',max_eq_left (by linarith : 0≤ -z),mul_zero,add_zero,
          show q*(C+v*(-z))=q*C+(-(q*v)*z) by ring,Real.exp_add]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le

variable {a : LSV.Heston.LocalVariance} {P : PositiveParameters}

theorem PositiveInput.periodic_variance_power (F : PositiveInput a P) (n k : ℕ) (t x z q : ℝ)
    (hx : |x| ≤ driftTorusRadius k) (hz : |z| ≤ driftTorusRadius k) (hq : 0 ≤ q) :
    (originalVarianceApproximation a.T k (F.coefficients n).ell (t,(x,z)))^q ≤
      Real.exp (q*(P.logUpper+P.omega+P.mv))*(Real.exp (q*P.mv*z)+Real.exp (-(q*P.omega)*z)) := by
  have h := (F.periodic_log_bounds n k t x z hx hz).2
  unfold originalVarianceApproximation
  apply positive_asymmetric_power_envelope _ _ _ _ _ _ hq
  linarith only [h]

theorem PositiveInput.periodic_variance_inverse_power (F : PositiveInput a P) (n k : ℕ) (t x z q : ℝ)
    (hx : |x| ≤ driftTorusRadius k) (hz : |z| ≤ driftTorusRadius k) (hq : 0 ≤ q) :
    (originalVarianceApproximation a.T k (F.coefficients n).ell (t,(x,z)))^(-q) ≤
      Real.exp (q*(P.logLower+P.gamma+P.mMinus))*(Real.exp (q*P.mMinus*z)+Real.exp (-(q*P.gamma)*z)) := by
  have h := (F.periodic_log_bounds n k t x z hx hz).1
  let ell := originalLogVarianceApproximation a.T k (F.coefficients n).ell (t,(x,z))
  have hb : -ell ≤ P.logLower+P.gamma+P.mMinus+P.mMinus*max z 0+P.gamma*max (-z) 0 := by
    change -(P.logLower+P.gamma+P.mMinus)-P.gamma*max (-z) 0-P.mMinus*max z 0 ≤ ell at h
    linarith
  have hp := positive_asymmetric_power_envelope (-ell) z q (P.logLower+P.gamma+P.mMinus) P.mMinus P.gamma hq hb
  change (Real.exp ell)^(-q) ≤ _
  rw [positive_exp_rpow] at hp ⊢
  simpa only [neg_mul,mul_neg] using hp

end
end LSV.PositiveFactor.Scaffold
