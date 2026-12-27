/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftWeight

/-! A uniform second derivative bound for the logarithmic localization score. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The second derivative of the smooth localization score has its
explicit rational expression in the distance to the band center. -/
theorem hasDerivAt_deriv_cirPriceBandScore (j x : ℝ) :
    HasDerivAt (deriv (cirPriceBandScore j)) (3*(x-j)/(Real.sqrt (1+(x-j)^2))^5) x := by
  have he : deriv (cirPriceBandScore j) = fun t => -1/(Real.sqrt (1+(t-j)^2))^3 :=
    funext fun t => (hasDerivAt_cirPriceBandScore j t).deriv
  rw [he]
  have hpos : 0 < 1+(x-j)^2 := by positivity
  have hs : 0 < Real.sqrt (1+(x-j)^2) := Real.sqrt_pos.2 hpos
  have h₀ : HasDerivAt (fun t : ℝ => 1+(t-j)^2) (2*(x-j)) x := by
    simpa using (((hasDerivAt_id x).sub_const j).pow 2).const_add (1 : ℝ)
  have h₁ := h₀.sqrt hpos.ne'
  let p := Real.sqrt (1+(x-j)^2)
  let q := 2*(x-j)/(2*p)
  have h₃ : HasDerivAt (fun t => ((Real.sqrt (1+(t-j)^2))^3)⁻¹)
      (-(3*p^(3-1)*q)/(p^3)^2) x := (h₁.pow 3).inv (pow_ne_zero _ hs.ne')
  have h₄ := h₃.neg
  have hEq : (fun t : ℝ => -((Real.sqrt (1+(t-j)^2))^3)⁻¹) =
      fun t => -1/(Real.sqrt (1+(t-j)^2))^3 := by
    funext t
    rw [neg_div,one_div]
  change HasDerivAt (fun t => -((Real.sqrt (1+(t-j)^2))^3)⁻¹) _ x at h₄
  rw [hEq] at h₄
  refine h₄.congr_deriv ?_
  change _ = 3*(x-j)/p^5
  dsimp only [q]
  field_simp [show p ≠ 0 from hs.ne']
  ring

/-- The derivative of the band score is three-Lipschitz with a constant
that is uniform in the localization center. -/
theorem cirPriceBandScore_deriv_lipschitz (j : ℝ) : LipschitzWith 3 (deriv (cirPriceBandScore j)) := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_deriv_cirPriceBandScore j x).differentiableAt)
    (fun x => ?_)
  let s := Real.sqrt (1+(x-j)^2)
  have h₀ : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt (show 1 ≤ 1+(x-j)^2 by linarith [sq_nonneg (x-j)])
  have h₁ : 0 < s := zero_lt_one.trans_le h₀
  have h₂ : |x-j| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h₅ : s ≤ s^5 := by
    conv_lhs => rw [← mul_one s]
    rw [show s^5 = s*s^4 by ring]
    exact mul_le_mul_of_nonneg_left (one_le_pow₀ h₀) h₁.le
  change ‖deriv (deriv (cirPriceBandScore j)) x‖ ≤ (3 : ℝ)
  rw [(hasDerivAt_deriv_cirPriceBandScore j x).deriv]
  change |3*(x-j)/s^5| ≤ 3
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 3),abs_of_pos (pow_pos h₁ _),
    div_le_iff₀ (pow_pos h₁ _)]
  exact mul_le_mul_of_nonneg_left (h₂.trans h₅) (by norm_num)

end DufetelleMath.MathematicalFinance
