import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Exact normalized horizontal and covariance currents in physical price coordinates. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The diagonal nonlinear flux has the usual price score and drift after
dividing the physical current by the reference price density. -/
theorem cirRelativePriceCurrent_eq {Q P : ℝ → ℝ} {x Qx Px : ℝ}
    (hQ : HasDerivAt Q Qx x) (hP : HasDerivAt P Px x) (hp : 0 < Q x)
    (a m : ℝ) :
    (a*m/2)*((deriv (fun z => Q z*P z) x+Q x*P x)/Q x) =
      (a*m/2)*(Px+(1+Qx/Q x)*P x) := by
  rw [(hQ.fun_mul hP).deriv]
  field_simp [hp.ne']
  ring

/-- Placing the mixed derivative in factor divergence leaves a single
price differentiation of the physical covariance input. -/
theorem cirRelativeCovarianceCurrent_eq {Q c P : ℝ → ℝ} {x Qx cx Px : ℝ}
    (hQ : HasDerivAt Q Qx x) (hc : HasDerivAt c cx x) (hP : HasDerivAt P Px x)
    (hp : 0 < Q x) (y : ℝ) :
    y*(deriv (fun z => Q z*c z*P z) x/Q x) =
      y*(c x*Px+(cx+c x*(Qx/Q x))*P x) := by
  rw [((hQ.fun_mul hc).fun_mul hP).deriv]
  field_simp [hp.ne']
  ring

end DufetelleMath.MathematicalFinance
