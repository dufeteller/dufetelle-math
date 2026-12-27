/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Approximation.Coefficients
import LSV.Heston.CIR.GeneratorAlgebra
import LSV.Analysis.PhysicalFactorGenerator

/-! Generator of a test of the physical CIR factor in logarithmic coordinates. -/

set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open HestonPreparation

/-- The factor generator comes from the actual calibrated LSV coefficients.
For a test of `exp z` alone, the price and mixed derivatives vanish. -/
theorem regularized_cir_generator (A : LocalVariance) (P : CIRParameters) (n : ℕ)
    (p : ℝ × (ℝ × ℝ) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ y > 0, DifferentiableAt ℝ f y)
    (hf' : ∀ y > 0, DifferentiableAt ℝ (deriv f) y) (t x z : ℝ) :
    (regularized_coefficients A P n).wholeSpaceGenerator p
      (fun w : ℝ × ℝ => f (Real.exp w.2)) (t, (x, z)) =
      P.kappa * (P.theta - Real.exp z) * deriv f (Real.exp z) +
      (P.xi ^ 2 * (Real.exp z) ^ 2 / (Real.exp z + epsilon n)) / 2 *
        deriv (deriv f) (Real.exp z) := by
  rw [LSV.physical_factor_generator _ p f hf hf' t x z]
  change (Real.exp z * (regularizedDrift P.kappa P.theta P.xi (epsilon n) (Real.exp z) +
      regularizedEta P.xi (epsilon n) (Real.exp z)^2/2)) * deriv f (Real.exp z) +
    (Real.exp z)^2 * regularizedEta P.xi (epsilon n) (Real.exp z)^2/2 *
      deriv (deriv f) (Real.exp z) = _
  rw [regularized_eta_square P.xi (epsilon n) (Real.exp z) (epsilon_pos n) (Real.exp_pos z)]
  have he := factor_generator_chain P.kappa P.theta P.xi (epsilon n) (Real.exp z)
    (deriv f (Real.exp z)) (deriv (deriv f) (Real.exp z)) (Real.exp_pos z)
  have hy : 0 < Real.exp z + epsilon n := add_pos (Real.exp_pos z) (epsilon_pos n)
  unfold logDrift etaSq at he
  unfold regularizedDrift
  rw [show P.xi ^ 2 / (2 * (Real.exp z + epsilon n)) =
      P.xi ^ 2 / (Real.exp z + epsilon n) / 2 by
    field_simp [hy.ne']]
  linear_combination he

end
end LSV.Heston
