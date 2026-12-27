/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPolynomialJetBudgets
import DufetelleMath.MathematicalFinance.CIRStationaryPricePathJetOrbits

/-! Strong translated coefficient orbits for the compensated Gaussian price reference. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace DufetelleMath.MathematicalFinance

/-- The compensating coefficient paths expressed in relative price jets have strong derivatives
of every finite order in either physical Bochner band, with bounds independent of the center and horizon. -/
theorem exists_cirCompensatedGaussian_polynomialPath_orbits {b : ℝ} (hb : 1 ≤ b)
    (p : MvPolynomial ℕ ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ν rate a T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ha : 0 ≤ a)
      (hT : 0 ≤ T) (j : ℝ) (heavy : Bool),
        let B (k : ℕ) := cirCompensatedGaussian_polynomialPath (T := T) ha hb
          ((cirRelativePriceJetDerivation : MvPolynomial ℕ ℝ → MvPolynomial ℕ ℝ)^[k] p)
        let u (k : ℕ) := cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j (B k))
        let orb := fun d => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j heavy
          (volume.restrict (Ioc 0 T)) d (u 0)
        ContDiff ℝ n orb ∧ ∀ k ≤ n, iteratedDeriv k orb 0 = u k ∧ ‖iteratedDeriv k orb 0‖ ≤ M := by
  obtain ⟨M,hM,K,hK,hJet⟩ := exists_cirCompensatedGaussian_polynomialPathJet hb p n
  refine ⟨M,hM,?_⟩
  intro ν rate a T hν hr ha hT j heavy B u orb
  have h := hJet (T := T) ha
  exact cirBochnerBoundedPriceCoefficientPath_priceJet hν hr j heavy hT B n h.1 K hK h.2.1 h.2.2.1 h.2.2.2

/-- The physical compensated drift is the polynomial `a/2 * (1 + R₁)`. -/
theorem cirCompensatedGaussian_polynomialPath_drift {a b T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    cirCompensatedGaussian_polynomialPath (T := T) ha hb (MvPolynomial.C (a/2)*(1+MvPolynomial.X 1)) =
      cirGaussianCompensatedDriftPath ha hb := by
  ext t x
  rw [cirCompensatedGaussian_polynomialPath_apply,cirGaussianCompensatedDriftPath_apply]
  simp only [map_mul,map_add,map_one,MvPolynomial.eval_C,MvPolynomial.eval_X]

/-- The physical compensated reaction is the polynomial `a/2 * (R₁ + R₂)`. -/
theorem cirCompensatedGaussian_polynomialPath_reaction {a b T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    cirCompensatedGaussian_polynomialPath (T := T) ha hb
      (MvPolynomial.C (a/2)*(MvPolynomial.X 1+MvPolynomial.X 2)) =
      cirGaussianCompensatedReactionPath ha hb := by
  ext t x
  rw [cirCompensatedGaussian_polynomialPath_apply,cirGaussianCompensatedReactionPath_apply]
  simp only [map_mul,map_add,MvPolynomial.eval_C,MvPolynomial.eval_X]

/-- The compensating correlation is the exact scalar multiple of the polynomial drift. -/
theorem cirCompensatedGaussian_polynomialPath_correlation {a b T : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (ν ξ θ : ℝ) :
    cirCompensatedGaussian_polynomialPath (T := T) ha hb
      (MvPolynomial.C (Real.sqrt θ/(ν*ξ*Real.sqrt a))*(MvPolynomial.C (a/2)*(1+MvPolynomial.X 1))) =
      cirGaussianCompensatedCorrelationPath ha hb ν ξ θ := by
  ext t x
  rw [cirCompensatedGaussian_polynomialPath_apply,cirGaussianCompensatedCorrelationPath_apply,
    cirGaussianCompensatedDriftPath_apply]
  simp only [map_mul,map_add,map_one,MvPolynomial.eval_C,MvPolynomial.eval_X]

end DufetelleMath.MathematicalFinance
