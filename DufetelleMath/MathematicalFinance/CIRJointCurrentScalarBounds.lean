/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointIncrementPair

/-! Scalar estimates for each class multiplying a joint current. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

/-- A common bound for the principal and lower-order terms. Here the
reference coefficients and the scalar profiles are bounded by M and
the two multiplier coordinates are bounded by δ. -/
theorem cirJointCurrentScalarBounds {a d b e w w' M δ : ℝ}
    (ha : |a| ≤ M) (hd : |d| ≤ M) (hw : |w| ≤ M) (hw' : |w'| ≤ M)
    (hb : |b| ≤ δ) (he : |e| ≤ δ) :
    |a*(b*w)| ≤ 3*M^2*δ ∧
    |d*(b*w)+a*(b*w'+e*w)| ≤ 3*M^2*δ ∧
    |a*(b*w'+e*w)+d*(b*w)| ≤ 3*M^2*δ := by
  have hm := (abs_nonneg _).trans ha
  have hδ := (abs_nonneg _).trans hb
  have bound {x y z : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ δ) (hz : |z| ≤ M) :
      |x*(y*z)| ≤ M^2*δ := by
    rw [abs_mul,abs_mul,show M^2*δ = M*(δ*M) by ring]
    exact mul_le_mul hx (mul_le_mul hy hz (abs_nonneg _) hδ)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hm
  have pair : |d*(b*w)+a*(b*w'+e*w)| ≤ 3*M^2*δ := by
    rw [mul_add a]
    refine (abs_add_le _ _).trans ((add_le_add (bound hd hb hw)
      ((abs_add_le _ _).trans (add_le_add (bound ha hb hw') (bound ha he hw)))).trans_eq ?_)
    ring
  exact ⟨(bound ha hb hw).trans (by nlinarith only [mul_nonneg (sq_nonneg M) hδ]),pair,
    by rw [add_comm]; exact pair⟩

end DufetelleMath.MathematicalFinance
