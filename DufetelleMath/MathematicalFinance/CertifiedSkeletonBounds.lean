import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Deterministic identities for variance skeleton and quartic error budgets. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Substituting the exact CIR increment in the skeleton update
leaves the Brownian contribution and the drift correction from the
left endpoint approximation. -/
theorem cirSkeleton_correlated_increment_eq
    {κ θ ξ ρ ℓ left right Δ occupation factorNoise : ℝ} (hξ : ξ ≠ 0)
    (hCIR : right-left = κ*θ*Δ-κ*occupation+ξ*factorNoise) :
    ρ*ℓ*(right-left-κ*θ*Δ+κ*left*Δ)/ξ =
      ρ*ℓ*factorNoise+(ρ*κ*ℓ/ξ)*(left*Δ-occupation) := by
  rw [hCIR]
  field_simp [hξ]
  ring

/-- The exact square-root modulus remains valid at a reachable
zero of the variance factor. -/
theorem sq_sqrt_sub_sqrt_le_abs_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x-Real.sqrt y)^2 ≤ |x-y| := by
  have hX := Real.sq_sqrt hx
  have hY := Real.sq_sqrt hy
  by_cases h : x ≤ y
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hD := mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))
    nlinarith only [hX,hY,hD]
  · have h' : y ≤ x := le_of_not_ge h
    rw [abs_of_nonneg (sub_nonneg.mpr h')]
    have hD := mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr (Real.sqrt_le_sqrt h'))
    nlinarith only [hX,hY,hD]

/-- Young's inequality with the two adjustable quartic absorptions gives
the exact constant used for the weighted fourth-moment test. -/
theorem quartic_variation_source_bound {x a j k : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hj : 0 < j) (hk : 0 < k) :
    a*x^3+6*x^2 ≤ (3*j/4+k)*x^4+(a^4/(4*j^3)+9/k) := by
  let u := a/j
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hYoung₁ : a*x^3 ≤ 3*j/4*x^4+a^4/(4*j^3) := by
    have hP := mul_nonneg (sq_nonneg (x-u))
      (show 0 ≤ 3*x^2+2*u*x+u^2 by positivity)
    have hScaled := mul_nonneg (show 0 ≤ j/4 by positivity) hP
    have hJ : j*u = a := by dsimp only [u]; field_simp [hj.ne']
    have hU : (j/4)*u^4 = a^4/(4*j^3) := by
      dsimp only [u]
      field_simp [hj.ne']
    have hA : (j/4)*((x-u)^2*(3*x^2+2*u*x+u^2)) =
        3*j/4*x^4-(j*u)*x^3+(j/4)*u^4 := by ring
    rw [hA,hJ,hU] at hScaled
    linarith only [hScaled]
  have hYoung₂ : 6*x^2 ≤ k*x^4+9/k := by
    have hScaled := mul_nonneg (inv_nonneg.mpr hk.le) (sq_nonneg (k*x^2-3))
    have he : k⁻¹*(k*x^2-3)^2 = k*x^4-6*x^2+9/k := by
      field_simp [hk.ne']
      ring
    rw [he] at hScaled
    linarith only [hScaled]
  linarith only [hYoung₁,hYoung₂]

/-- The parameter enclosure obtained from a contractive market chart
propagates to the coupon through its return Lipschitz budget. -/
theorem calibratedCoupon_error_le_of_curve_residual
    {E : Type*} [NormedAddCommGroup E]
    (price : E → ℝ) (candidate root : E) {k D residual m q : ℝ}
    (hk : 0 ≤ k) (hD : 0 ≤ D)
    (hParam : ‖candidate-root‖ ≤ residual/(2*m*(1-q)))
    (hPrice : |price candidate-price root| ≤ k*D*‖candidate-root‖) :
    |price candidate-price root| ≤ k*D*residual/(2*m*(1-q)) := by
  have h := mul_le_mul_of_nonneg_left hParam (mul_nonneg hk hD)
  exact hPrice.trans (h.trans_eq (mul_div_assoc _ _ _).symm)

end DufetelleMath.MathematicalFinance
