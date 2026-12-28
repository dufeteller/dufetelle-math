/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.CenteredFourthExpansion
import Mathlib.Tactic.NormNum
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Exact factor budgets for a normalized exponential Gaussian variance. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace DufetelleMath.MathematicalFinance

/-- The exponential of a Gaussian coordinate, normalized by its mean. -/
noncomputable def normalizedLognormalFactor (m : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  Real.exp (x - m - (v : ℝ)/2)

private theorem normalizedLognormalFactor_rpow (m : ℝ) (v : ℝ≥0) (t x : ℝ) :
    normalizedLognormalFactor m v x ^ t = Real.exp (-t * (m + (v : ℝ) / 2)) * Real.exp (t*x) := by
  unfold normalizedLognormalFactor
  rw [← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

/-- Every real direct or inverse moment is integrable. The statement
includes the zero-variance Gaussian. -/
theorem integrable_normalizedLognormalFactor_rpow (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    Integrable (fun x => normalizedLognormalFactor m v x ^ t) (gaussianReal m v) := by
  simp_rw [normalizedLognormalFactor_rpow]
  exact (integrable_exp_mul_gaussianReal (μ := m) (v := v) t).const_mul _

/-- Exact real moments of the normalized factor. -/
theorem integral_normalizedLognormalFactor_rpow (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    (∫ x, normalizedLognormalFactor m v x ^ t ∂gaussianReal m v) =
      Real.exp ((v : ℝ) * t * (t-1)/2) := by
  simp_rw [normalizedLognormalFactor_rpow]
  rw [integral_const_mul]
  change _ * mgf id (gaussianReal m v) t = _
  rw [mgf_id_gaussianReal, ← Real.exp_add]
  congr 1
  ring

private theorem normalizedLognormalFactor_natMoment (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (∫ x, normalizedLognormalFactor m v x ^ n ∂gaussianReal m v) =
      Real.exp ((v : ℝ) * (n : ℝ) * ((n : ℝ)-1)/2) := by
  simpa only [Real.rpow_natCast] using integral_normalizedLognormalFactor_rpow m v (n : ℝ)

private theorem integrable_normalizedLognormalFactor_pow (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x => normalizedLognormalFactor m v x ^ n) (gaussianReal m v) := by
  simpa only [Real.rpow_natCast] using integrable_normalizedLognormalFactor_rpow m v (n : ℝ)

/-- The formula used for the inverse fourth moment in the §26 table. -/
theorem inverseFourthMoment_normalizedLognormalFactor (m : ℝ) (v : ℝ≥0) :
    (∫ x, ((normalizedLognormalFactor m v x)^4)⁻¹ ∂gaussianReal m v) = Real.exp (10*(v : ℝ)) := by
  have h := integral_normalizedLognormalFactor_rpow m v (-4)
  have he (x : ℝ) : normalizedLognormalFactor m v x ^ (-4 : ℝ) = ((normalizedLognormalFactor m v x)^4)⁻¹ := by
    rw [Real.rpow_neg (show 0 ≤ normalizedLognormalFactor m v x from (Real.exp_pos _).le)]
    norm_cast
  simp_rw [he] at h
  convert h using 2
  ring

/-- The centered fourth moment used for the exponential Gaussian factor. -/
theorem centeredFourthMoment_normalizedLognormalFactor (m : ℝ) (v : ℝ≥0) :
    (∫ x, (normalizedLognormalFactor m v x-1)^4 ∂gaussianReal m v) =
      Real.exp (6*(v : ℝ)) - 4*Real.exp (3*(v : ℝ)) + 6*Real.exp (v : ℝ) - 3 := by
  let V := normalizedLognormalFactor m v
  have h4 := integrable_normalizedLognormalFactor_pow m v 4
  have h3 := integrable_normalizedLognormalFactor_pow m v 3
  have h2 := integrable_normalizedLognormalFactor_pow m v 2
  have h1 : Integrable V (gaussianReal m v) := by
    simpa only [pow_one] using integrable_normalizedLognormalFactor_pow m v 1
  have h' : (∫ x, V x ∂gaussianReal m v) = 1 := by
    have h := normalizedLognormalFactor_natMoment m v 1
    norm_num [V] at h ⊢
    exact h
  rw [DufetelleMath.Probability.integral_sub_one_pow_four h1 h2 h3 h4 h']
  simp_rw [V, normalizedLognormalFactor_natMoment]
  push_cast
  rw [show (v : ℝ)*4*(4-1)/2 = 6*(v : ℝ) by ring,
    show (v : ℝ)*3*(3-1)/2 = 3*(v : ℝ) by ring,
    show (v : ℝ)*2*(2-1)/2 = (v : ℝ) by ring]

/-- The centered Gaussian exponential fourth moment is monotone in the
log variance throughout the physically relevant range. -/
theorem monotoneOn_logGaussianCenteredFourthMoment : MonotoneOn
    (fun z : ℝ => Real.exp (6*z) - 4*Real.exp (3*z) + 6*Real.exp z - 3) (Set.Ici 0) := by
  intro a ha b hb hab
  let A := Real.exp a - 1
  let B := Real.exp b - 1
  have ha' : 0 ≤ A := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr ha)
  have hAB : A ≤ B := sub_le_sub_right (Real.exp_le_exp.mpr hab) _
  have eq (z : ℝ) : Real.exp (6*z) - 4*Real.exp (3*z) + 6*Real.exp z - 3 =
      (Real.exp z-1)^6 + 6*(Real.exp z-1)^5 + 15*(Real.exp z-1)^4 +
        16*(Real.exp z-1)^3 + 3*(Real.exp z-1)^2 := by
    rw [show Real.exp (6*z) = Real.exp z ^ 6 from Real.exp_nat_mul z 6,
      show Real.exp (3*z) = Real.exp z ^ 3 from Real.exp_nat_mul z 3]
    ring
  dsimp only
  rw [eq,eq]
  change A^6+6*A^5+15*A^4+16*A^3+3*A^2 ≤ B^6+6*B^5+15*B^4+16*B^3+3*B^2
  gcongr

end DufetelleMath.MathematicalFinance
