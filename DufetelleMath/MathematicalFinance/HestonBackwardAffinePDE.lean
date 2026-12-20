import DufetelleMath.MathematicalFinance.HestonAffineTestDerivatives

/-! The exact backward equation of the affine Heston test. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The affine Heston test with its two ODE coefficients solves the
backward generator equation at every point where the ODE is satisfied. -/
theorem hestonBackwardAffineTest_pde {A B : ℝ → ℂ} {κ θ ξ ρ a T u t x y : ℝ}
    (hA : HasDerivAt A ((κ:ℂ)*θ*B (T-t)) (T-t))
    (hB : HasDerivAt B (hestonCharacteristicRiccati κ ξ ρ a u (B (T-t))) (T-t)) :
    let Φ := hestonBackwardAffineTest A B T u
    let a' : ℂ := a
    deriv (fun s => Φ s x y) t+
      (-(a'^2*y/2))*deriv (fun s => Φ t s y) x+
      ((κ:ℂ)*(θ-y))*deriv (fun s => Φ t x s) y+
      (a'^2*y/2)*deriv (fun s => deriv (fun v => Φ t v y) s) x+
      ((ρ:ℂ)*ξ*a'*y)*deriv (fun s => deriv (fun v => Φ t v s) x) y+
      ((ξ:ℂ)^2*y/2)*deriv (fun s => deriv (fun v => Φ t x v) s) y = 0 := by
  intro Φ a'
  have h := hestonBackwardAffineTest_spatial_second A B T u t x y
  rw [(hasDerivAt_hestonBackwardAffineTest_time (u := u) (x := x) (y := y) hA hB).deriv,
    (hasDerivAt_hestonBackwardAffineTest_price A B T u t x y).deriv,
    (hasDerivAt_hestonBackwardAffineTest_factor A B T u t x y).deriv,h.1,h.2.1,h.2.2]
  have hGen := hestonAffineBackwardGenerator_zero κ θ ξ ρ a u y (B (T-t)) (Φ t x y)
  simpa only [mul_comm (y : ℂ) (hestonCharacteristicRiccati κ ξ ρ a u (B (T-t)))] using hGen

end DufetelleMath.MathematicalFinance
