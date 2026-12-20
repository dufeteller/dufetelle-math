import DufetelleMath.MathematicalFinance.HestonAffineCharacteristic

/-! Spatial generator and backward cancellation of the Heston affine test. -/

open Complex

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The spatial generator applied to the affine Fourier exponential has
a constant immigration term and a linear-in-factor Riccati term. -/
theorem hestonAffineGenerator_rate (κ θ ξ ρ a u y : ℝ) (B : ℂ) :
    let A : ℂ := a
    let J : ℂ := I*u
    (-(A^2*y/2))*J+((κ:ℂ)*(θ-y))*B+(A^2*y/2)*J^2+
      ((ρ:ℂ)*ξ*A*y)*J*B+((ξ:ℂ)^2*y/2)*B^2 =
      (κ:ℂ)*θ*B+y*hestonCharacteristicRiccati κ ξ ρ a u B := by
  intro A J
  dsimp only [A,J,hestonCharacteristicRiccati]
  ring

/-- With the affine ODE, the backward affine Heston test cancels the
spatial generator, including the mixed price–factor term. -/
theorem hestonAffineBackwardGenerator_zero (κ θ ξ ρ a u y : ℝ) (B Φ : ℂ) :
    let A : ℂ := a
    let J : ℂ := I*u
    (-((κ:ℂ)*θ*B+y*hestonCharacteristicRiccati κ ξ ρ a u B)*Φ+
      (-(A^2*y/2))*(J*Φ)+((κ:ℂ)*(θ-y))*(B*Φ)+(A^2*y/2)*(J^2*Φ)+
      ((ρ:ℂ)*ξ*A*y)*(J*B*Φ)+((ξ:ℂ)^2*y/2)*(B^2*Φ) = 0) := by
  intro A J
  dsimp only [A,J,hestonCharacteristicRiccati]
  ring

end DufetelleMath.MathematicalFinance
